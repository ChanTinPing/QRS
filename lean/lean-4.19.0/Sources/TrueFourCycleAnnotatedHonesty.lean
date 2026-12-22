module

public import TrueFourCycleMarkedAliasBookkeeping
@[expose] public section

/-! Static honesty of every potential ask is inherited by an already
stored marker as well as the proposed conflicting one. Coordinates
may be merged by a projection, but the physical marker is not. -/
namespace JSP960.TrueFourCycle.AnnotatedProgram
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Eager
open JSP960.BookJointSurvival JSP960.BookJointSurvival.FirstRead

variable {Q R K V E A : Type*}

def AllAsks (ok : Q→E→Prop) : AnnotatedProgram Q V E A→Prop
  | .stop _ => True
  | .emit _ next => AllAsks ok next
  | .ask q e next => ok q e ∧ ∀ v,AllAsks ok (next v)

theorem AllAsks.bind {B : Type*} {ok : Q→E→Prop}
    {P : AnnotatedProgram Q V E A} (h : AllAsks ok P)
    {K : A→AnnotatedProgram Q V E B} (hK : ∀ a,AllAsks ok (K a)) :
    AllAsks ok (P.bind K) := by
  induction P with
  | stop a => exact hK _
  | emit e next ih => exact ih h
  | ask q e next ih =>
    exact ⟨h.1,fun v=>ih v (h.2 v)⟩

theorem AllAsks.relabel {ok : Q→E→Prop} {ok' : R→E→Prop} (key : Q→R)
    {P : AnnotatedProgram Q V E A} (h : AllAsks ok P)
    (him : ∀ q e,ok q e → ok' (key q) e) : AllAsks ok' (P.relabel key) := by
  induction P with
  | stop a => trivial
  | emit e next ih => exact ih h
  | ask q e next ih => exact ⟨him _ _ h.1,fun v => ih v (h.2 v)⟩

theorem readRecorded_allAsks (ok : Q→E→Prop) (read : Q→E) (qs : List Q)
    (hOk : ∀ q∈qs,ok q (read q)) :
    AllAsks ok (readRecorded (V:=V) read qs) := by
  induction qs with
  | nil => trivial
  | cons q qs ih =>
    exact ⟨hOk _ (by simp),fun _ => (ih (fun p hp => hOk p (List.mem_cons_of_mem _ hp))).bind
      (fun _ => True.intro)⟩

theorem stopped_alias_markers_honest [DecidableEq Q] [DecidableEq K]
    {ok : Q→E→Prop} (kind : Q→K) (get : Q→V)
    (s : SeenMarkers Q K E) (P : AnnotatedProgram Q V E A) (hP : AllAsks ok P)
    (hS : ∀ k q e,s k=some (q,e) → ok q e)
    (r q : Q) (d e : E) (h : ((P.stopWithMarkers kind s).run get).2=.inr ((r,d),(q,e))) :
    ok r d ∧ ok q e := by
  induction P generalizing s with
  | stop a => simp [stopWithMarkers,run] at h
  | emit e' next ih =>
    simp only [stopWithMarkers,run] at h
    exact ih s hP hS h
  | ask q' e' next ih =>
    cases hSeen : s (kind q') with
    | none =>
      simp only [stopWithMarkers,hSeen,run] at h
      apply ih _ _ (hP.2 (get q')) _ h
      intro k u z hk
      by_cases he : k=kind q'
      · have hh : q'=u ∧ e'=z := by simpa [rememberMarker,he] using hk
        rw [←hh.1,←hh.2]
        exact hP.1
      · exact hS k u z (by simpa [rememberMarker,he] using hk)
    | some u =>
      rcases u with ⟨r',d'⟩
      by_cases hR : r'=q'
      · simp only [stopWithMarkers,hSeen,hR,ite_true,run] at h
        exact ih _ s (hP.2 _) hS h
      · simp only [stopWithMarkers,hSeen,hR,ite_false,run,Sum.inr.injEq,Prod.mk.injEq] at h
        obtain ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩ := h
        exact ⟨hS _ _ _ hSeen,hP.1⟩

end JSP960.TrueFourCycle.AnnotatedProgram

namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open AnnotatedProgram

variable {O C V : Type*} [LinearOrder V]

def isCatalogRead (catalog : C→List O) (o : O) (a : Action C O) : Prop :=
  ∃ c,o∈catalog c ∧ a=.read c o

private theorem annotatedTimedBatch_allAsks (ok : O→Action C O→Prop)
    (child : O→V→EventScanner C O V) (hChild : ∀ o v,AllAsks ok (child o v))
    (c : C) (t : V) (qs : List (O×V)) :
    AllAsks ok (annotatedTimedBatch child c t qs) := by
  induction qs with
  | nil => trivial
  | cons p qs ih =>
    rcases p with ⟨o,v⟩
    unfold annotatedTimedBatch
    split
    · apply (hChild o v).bind
      intro b
      cases b
      · exact ih
      · trivial
    · exact ih

theorem annotatedTimed_all_catalogReads (catalog : C→List O) (next : O→C)
    (k : ℕ) (c : C) (t : V) :
    AllAsks (isCatalogRead catalog) (annotatedTimed catalog next k c t) := by
  induction k generalizing c t with
  | zero => trivial
  | succ k ih =>
    have hh : AllAsks (isCatalogRead catalog)
        (readRecorded (V:=V) (Action.read c) (catalog c)) :=
      readRecorded_allAsks _ _ _ (fun o ho => ⟨c,ho,rfl⟩)
    exact hh.bind (fun _ => annotatedTimedBatch_allAsks _ _ (fun o v => ih (next o) v) _ _ _)

end JSP960.TrueFourCycle

