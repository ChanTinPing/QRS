module

public import TrueFourCycleEffectiveTapeFactorization
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset
open scoped BigOperators ENNReal
noncomputable section

/-- Exact Fubini for two probes of the same mark array: conditional on
the marks the lifetime coordinates can be integrated by a rectangle.
It does not assert independent mark sections when the marks overlap. -/
theorem effective_marked_lifetime_rectangle {I X : Type*} [Fintype I]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : I→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (p : X→Prop) [DecidablePred p]
    (l r : X→I→Option ℝ)
    (hEvent : MeasurableSet {z : X×(I→ℝ) | p z.1 ∧
      ∀ i,z.2 i∈effectiveDeadlineSet (l z.1 i) ∧ z.2 i∈effectiveDeadlineSet (r z.1 i)}) :
    (μ.prod (Measure.pi ν)) {z : X×(I→ℝ) | p z.1 ∧
      ∀ i,z.2 i∈effectiveDeadlineSet (l z.1 i) ∧ z.2 i∈effectiveDeadlineSet (r z.1 i)} =
      ∫⁻ x, if p x then ∏ i,ν i (effectiveDeadlineSet (effectiveDeadlineMerge (l x i) (r x i))
        ) else 0 ∂μ := by
  rw [Measure.prod_apply hEvent]
  apply lintegral_congr
  intro x
  change (Measure.pi ν) {z : I→ℝ | p x ∧ ∀ i,z i∈effectiveDeadlineSet (l x i) ∧
    z i∈effectiveDeadlineSet (r x i)} = _
  by_cases hx : p x
  · rw [ite_eq_left hx]
    have hFib : {z : I→ℝ | p x ∧ ∀ i,z i∈effectiveDeadlineSet (l x i) ∧
        z i∈effectiveDeadlineSet (r x i)} =
        Set.univ.pi (fun i=>effectiveDeadlineSet (effectiveDeadlineMerge (l x i) (r x i))) := by
      ext z
      simp [hx,effectiveDeadlineSet_merge]
    rw [hFib,Measure.pi_pi]
  · rw [ite_eq_right hx]
    have hFib : {z : I→ℝ | p x ∧ ∀ i,z i∈effectiveDeadlineSet (l x i) ∧
        z i∈effectiveDeadlineSet (r x i)} = ∅ := by ext z; simp [hx]
    rw [hFib,measure_empty]

#print axioms effective_marked_lifetime_rectangle
end
end JSP960.TrueFourCycle
