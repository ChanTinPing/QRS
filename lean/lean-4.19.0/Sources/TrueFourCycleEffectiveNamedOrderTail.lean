module

public import TrueFourCycleEffectivePathFactorOrdered
public import BookJointSurvivalCombineChecks
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set JSP960.BookJointSurvival
open scoped ENNReal
noncomputable section

/-- A fixed prefix of d distinct marks can be decreasing in just one
ranking chamber. This exact factorial pays long effective paths
before any sum over possible omitted gate positions. -/
theorem effective_named_prefix_factorial_bound {L d : ℕ} (hd : d≤L)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] (t : ℝ) :
    (PriorityClockLaw.clockMeasure ν) {m : Fin L→ℝ | EffectiveOrderedMarkPrefix m d t}
      ≤ (d.factorial:ℝ≥0∞)⁻¹ := by
  let e : Fin d ↪ Fin L :=
    ⟨fun i=>⟨i.val,i.isLt.trans_le hd⟩,fun i j h=>Fin.ext (congrArg (fun z : Fin L=>z.val) h)⟩
  let r : Fin d ≃ Fin d := ⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩
  let f (x : Fin L→ℝ) (i : Fin d) : ℝ := x (e i)
  have hP : MeasurePreserving f (PriorityClockLaw.clockMeasure ν) (PriorityClockLaw.clockMeasure ν) :=
    JSP960.BookJointSurvival.FirstRead.clock_marginal_embedding ν e
  have hSub : {m : Fin L→ℝ | EffectiveOrderedMarkPrefix m d t} ⊆ f ⁻¹' PriorityClockLaw.chamber r := by
    intro x h
    change EffectiveOrderedMarkPrefix x d t at h
    change StrictMono (f x ∘ r)
    intro i j hij
    change x (e i.rev) < x (e j.rev)
    apply h.2 (e j.rev) (e i.rev)
    · change j.rev.val < i.rev.val
      rw [Fin.val_rev,Fin.val_rev]
      have hi := i.isLt
      have hj := j.isLt
      change i.val<j.val at hij
      omega
    · exact i.rev.isLt
  calc
    _ ≤ (PriorityClockLaw.clockMeasure ν) (f ⁻¹' PriorityClockLaw.chamber r) := measure_mono hSub
    _ = (PriorityClockLaw.clockMeasure ν) (PriorityClockLaw.chamber r) := by
      rw [←Measure.map_apply hP.measurable (PriorityClockLaw.measurable_chamber r),hP.map_eq]
    _ = _ := PriorityClockLaw.uniform_rank ν r

#print axioms effective_named_prefix_factorial_bound
end
end JSP960.TrueFourCycle
