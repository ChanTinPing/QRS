module

public import TrueFourCycleAnnotatedActualMixed
@[expose] public section

/-! We retain both actual physical marker actions when two distinct
logical keys would read the same physical priority. Owning a key
does not require the marker to be a function of that key: the same
logical coordinate can occur at several compatible callers. -/
namespace JSP960.TrueFourCycle.AnnotatedProgram
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Eager
open JSP960.BookJointSurvival JSP960.BookJointSurvival.FirstRead
open scoped List
variable {Q R K V E A : Type*}

def relabel (key : Q→R) : AnnotatedProgram Q V E A→AnnotatedProgram R V E A
  | .stop a => .stop a
  | .emit e next => .emit e (relabel key next)
  | .ask q e next => .ask (key q) e (fun v=>relabel key (next v))

theorem relabel_runs (key : Q→R) (get : R→V) (P : AnnotatedProgram Q V E A) :
    (P.relabel key).run get = P.run (get ∘ key) := by
  induction P with
  | stop a => rfl
  | emit e next ih => simp [relabel,run,ih]
  | ask q e next ih => simp [relabel,run,ih]

def SeenMarkers (Q K E : Type*) := K→Option (Q×E)

def rememberMarker [DecidableEq K] (s : SeenMarkers Q K E) (k : K) (q : Q) (e : E) :
    SeenMarkers Q K E := fun j => if j=k then some (q,e) else s j

def stopWithMarkers [DecidableEq Q] [DecidableEq K] (kind : Q→K) :
    SeenMarkers Q K E → AnnotatedProgram Q V E A → AnnotatedProgram Q V E (A⊕((Q×E)×(Q×E)))
  | _, .stop a => .stop (.inl a)
  | s, .emit e next => .emit e (stopWithMarkers kind s next)
  | s, .ask q e next =>
    match s (kind q) with
    | none => .ask q e (fun v => stopWithMarkers kind (rememberMarker s (kind q) q e) (next v))
    | some (r,d) => if r=q then .ask q e (fun v=>stopWithMarkers kind s (next v))
      else .stop (.inr ((r,d),(q,e)))

theorem stopped_marker_alias_next [DecidableEq Q] [DecidableEq K] (kind : Q→K)
    (get : Q→V) (s : SeenMarkers Q K E) (P : AnnotatedProgram Q V E A)
    (r q : Q) (d e : E)
    (h : ((P.stopWithMarkers kind s).run get).2 = .inr ((r,d),(q,e))) :
    ((P.stopWithMarkers kind s).run get).1++[e] <+: (P.run get).1 := by
  induction P generalizing s with
  | stop a => simp [stopWithMarkers,run] at h
  | emit e' next ih =>
    simp only [stopWithMarkers,run] at h ⊢
    exact (List.prefix_cons_inj e').mpr (ih s h)
  | ask q' e' next ih =>
    cases hS : s (kind q') with
    | none =>
      simp only [stopWithMarkers,hS,run] at h ⊢
      exact (List.prefix_cons_inj e').mpr (ih _ _ h)
    | some z =>
      rcases z with ⟨r',d'⟩
      by_cases hR : r'=q'
      · simp only [stopWithMarkers,hS,hR,ite_true,run] at h ⊢
        exact (List.prefix_cons_inj e').mpr (ih _ _ h)
      · simp only [stopWithMarkers,hS,hR,ite_false,run,Sum.inr.injEq,Prod.mk.injEq] at h ⊢
        rw [←h.2.2]
        exact ⟨(run get (next (get q'))).1,rfl⟩

theorem stopped_marker_alias_earlier [DecidableEq Q] [DecidableEq K] (kind : Q→K)
    (get : Q→V) (s : SeenMarkers Q K E) (P : AnnotatedProgram Q V E A)
    (prior : List E) (hs : ∀ k q e,s k=some (q,e)→kind q=k ∧ e∈prior)
    (r q : Q) (d e : E)
    (h : ((P.stopWithMarkers kind s).run get).2 = .inr ((r,d),(q,e))) :
    kind r=kind q ∧ r≠q ∧ d∈prior++((P.stopWithMarkers kind s).run get).1 := by
  induction P generalizing s prior with
  | stop a => simp [stopWithMarkers,run] at h
  | emit e' next ih =>
    simp only [stopWithMarkers,run] at h ⊢
    simpa only [List.append_assoc,List.singleton_append] using ih s (prior++[e'])
      (fun k q e hh => ⟨(hs k q e hh).1,List.mem_append_left _ (hs k q e hh).2⟩) h
  | ask q' e' next ih =>
    cases hS : s (kind q') with
    | none =>
      simp only [stopWithMarkers,hS,run] at h ⊢
      have hs' (k : K) (u : Q) (v : E)
          (hm : rememberMarker s (kind q') q' e' k=some (u,v)) :
          kind u=k ∧ v∈prior++[e'] := by
        by_cases hk : k=kind q'
        · obtain ⟨h₁,h₂⟩ : q'=u ∧ e'=v := by simpa [rememberMarker,hk] using hm
          exact ⟨h₁ ▸ hk.symm,h₂ ▸ List.mem_append_right _ (by simp)⟩
        · have hm' : s k=some (u,v) := by simpa [rememberMarker,hk] using hm
          exact ⟨(hs k u v hm').1,List.mem_append_left _ (hs k u v hm').2⟩
      simpa only [List.append_assoc,List.singleton_append] using ih _ _ (prior++[e']) hs' h
    | some z =>
      rcases z with ⟨r',d'⟩
      by_cases hR : r'=q'
      · simp only [stopWithMarkers,hS,hR,ite_true,run] at h ⊢
        simpa only [List.append_assoc,List.singleton_append] using ih _ s (prior++[e'])
          (fun k q e hh => ⟨(hs k q e hh).1,List.mem_append_left _ (hs k q e hh).2⟩) h
      · simp only [stopWithMarkers,hS,hR,ite_false,run,Sum.inr.injEq,Prod.mk.injEq] at h ⊢
        obtain ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩ := h
        exact ⟨(hs _ _ _ hS).1,hR,by simpa using (hs _ _ _ hS).2⟩

theorem first_marker_alias_is_old [DecidableEq Q] [DecidableEq K] (kind : Q→K)
    (get : Q→V) (P : AnnotatedProgram Q V E A) (r q : Q) (d e : E)
    (h : ((P.stopWithMarkers kind (fun _ => none)).run get).2 = .inr ((r,d),(q,e))) :
    kind r=kind q ∧ r≠q ∧ d∈((P.stopWithMarkers kind (fun _ => none)).run get).1 := by
  simpa only [List.nil_append] using stopped_marker_alias_earlier kind get _ P []
    (by simp) r q d e h

end JSP960.TrueFourCycle.AnnotatedProgram

