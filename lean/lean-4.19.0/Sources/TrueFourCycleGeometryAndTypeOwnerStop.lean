module

public import TrueFourCycleAnnotatedTypeOwnerMeasure
public import TrueFourCycleNativeFiniteTypeOwner
@[expose] public section

/-! A finite causal observation can stop at either the next
geometric overrun or the first different owner of a raw type.
The attempted action is recorded, but its clock is not read and
the geometry update is not applied. Both stopping decisions are
functions of the already started transcript, not of a future run. -/
namespace JSP960.TrueFourCycle.AnnotatedProgram
open JSP960.BookSingleSurvival JSP960.BookJointSurvival.FirstRead MeasureTheory
variable {Q I J K V E A X : Type*}

def stopAtMarkerGuard (guard : List E→E→Bool) :
    List E → AnnotatedProgram Q V E A → AnnotatedProgram Q V E (A⊕E)
  | _, .stop a => .stop (.inl a)
  | pref, .emit e next =>
    if guard pref e then .stop (.inr e) else .emit e (stopAtMarkerGuard guard (pref++[e]) next)
  | pref, .ask q e next =>
    if guard pref e then .stop (.inr e) else
      .ask q e (fun v=>stopAtMarkerGuard guard (pref++[e]) (next v))

def clipMarkerGuard (guard : List E→E→Bool) (a : A) :
    List E → List (Observed Q E) → List (Observed Q E)×(A⊕E)
  | _, [] => ([],.inl a)
  | pref, .inl e :: rest =>
    if guard pref e then ([],.inr e) else
      let r := clipMarkerGuard guard a (pref++[e]) rest
      ((.inl e)::r.1,r.2)
  | pref, .inr (q,e) :: rest =>
    if guard pref e then ([],.inr e) else
      let r := clipMarkerGuard guard a (pref++[e]) rest
      ((.inr (q,e))::r.1,r.2)

theorem marker_guard_observed_eq_clip
    (guard : List E→E→Bool) (get : Q→V) (pref : List E) (P : AnnotatedProgram Q V E A) :
    (P.stopAtMarkerGuard guard pref).observedRun get =
      clipMarkerGuard guard (P.observedRun get).2 pref (P.observedRun get).1 := by
  induction P generalizing pref with
  | stop a => rfl
  | emit e p ih =>
    cases h : guard pref e <;> simp [stopAtMarkerGuard,observedRun,clipMarkerGuard,h,ih]
  | ask q e p ih =>
    cases h : guard pref e <;> simp [stopAtMarkerGuard,observedRun,clipMarkerGuard,h,ih]

theorem marker_guard_comes_from_actual_prefix
    (guard : List E→E→Bool) (get : Q→V) (pref : List E) (P : AnnotatedProgram Q V E A)
    (e : E) (he : ((P.stopAtMarkerGuard guard pref).run get).2=.inr e) :
    ((((P.stopAtMarkerGuard guard pref).run get).1++[e]) <+: (P.run get).1) ∧
      guard (pref++((P.stopAtMarkerGuard guard pref).run get).1) e=true := by
  induction P generalizing pref with
  | stop a => simp [stopAtMarkerGuard,run] at he
  | emit w p ih =>
    cases hw : guard pref w
    · simp only [stopAtMarkerGuard,hw,Bool.false_eq_true,ite_false,run] at he ⊢
      obtain ⟨hpre,hg⟩ := ih (pref++[w]) he
      exact ⟨(List.prefix_cons_inj w).mpr hpre,
        by simpa only [List.append_assoc,List.singleton_append] using hg⟩
    · simp only [stopAtMarkerGuard,hw,ite_true,run,Sum.inr.injEq] at he ⊢
      subst e
      exact ⟨⟨(p.run get).1,rfl⟩,by simpa using hw⟩
  | ask q w p ih =>
    cases hw : guard pref w
    · simp only [stopAtMarkerGuard,hw,Bool.false_eq_true,ite_false,run] at he ⊢
      obtain ⟨hpre,hg⟩ := ih (get q) (pref++[w]) he
      exact ⟨(List.prefix_cons_inj w).mpr hpre,
        by simpa only [List.append_assoc,List.singleton_append] using hg⟩
    · simp only [stopAtMarkerGuard,hw,ite_true,run,Sum.inr.injEq] at he ⊢
      subst e
      exact ⟨⟨((p (get q)).run get).1,rfl⟩,by simpa using hw⟩

theorem marker_guard_preserves_fibers [MeasurableSpace X] [Countable Q] [Countable E] [Countable A]
    (guard : List E→E→Bool) (get : X→Q→V) (pref : List E)
    (P : AnnotatedProgram Q V E A) (h : MeasurableFibers (fun x=>P.observedRun (get x))) :
    MeasurableFibers (fun x=>(P.stopAtMarkerGuard guard pref).observedRun (get x)) := by
  simpa only [marker_guard_observed_eq_clip,Function.comp_def] using
    (h.comp (fun z=>clipMarkerGuard guard z.2 pref z.1))

theorem exact_geometry_and_type_ownership_stopped_signed [Fintype Q] [Fintype K]
    [Countable E] [Countable A] [DecidableEq Q] [DecidableEq K] [DecidableEq I] [DecidableEq J]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (base : Q→I) (kind : I→J) (key : Q→K)
    (hKey : ∀ a b,key a=key b → kind (base a)=kind (base b))
    (hBase : ∀ a b,base a=base b → key a=key b → a=b)
    (P : AnnotatedProgram Q ℝ E A) (guard : List E→E→Bool)
    (score : List E×((A⊕E)⊕((Q×E)×(Q×E)))→ℝ)
    (hPhysical : MeasurableFibers (fun x : Tape Q K ℝ=>P.observedRun (fun q=>x (.inr (key q)))))
    (hLogical : MeasurableFibers (fun x : Tape Q K ℝ=>P.observedRun (fun q=>x (.inl q)))) :
    let S := (P.stopAtMarkerGuard guard []).stopWithGroupOwner base kind (fun _=>none)
    (∫ x : Tape Q K ℝ,score (S.run (fun q=>x (.inr (key q)))) ∂(PriorityClockLaw.clockMeasure μ)) =
      ∫ x : Tape Q K ℝ,score (S.run (fun q=>x (.inl q))) ∂(PriorityClockLaw.clockMeasure μ) :=
  exact_group_owner_stopped_signed μ base kind key hKey hBase (P.stopAtMarkerGuard guard []) score
    (marker_guard_preserves_fibers guard _ [] P hPhysical) (marker_guard_preserves_fibers guard _ [] P hLogical)

end JSP960.TrueFourCycle.AnnotatedProgram

