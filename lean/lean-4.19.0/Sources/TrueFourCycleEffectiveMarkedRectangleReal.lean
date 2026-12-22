module

public import TrueFourCycleEffectiveMarkedRectangle
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset
open scoped BigOperators ENNReal
noncomputable section

theorem effective_marked_lifetime_rectangle_real {I X : Type*} [Fintype I]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : I→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (p : X→Prop) [DecidablePred p]
    (l r : X→I→Option ℝ)
    (hEvent : MeasurableSet {z : X×(I→ℝ) | p z.1 ∧
      ∀ i,z.2 i∈effectiveDeadlineSet (l z.1 i) ∧ z.2 i∈effectiveDeadlineSet (r z.1 i)}) :
    ((μ.prod (Measure.pi ν)) {z : X×(I→ℝ) | p z.1 ∧
      ∀ i,z.2 i∈effectiveDeadlineSet (l z.1 i) ∧ z.2 i∈effectiveDeadlineSet (r z.1 i)}).toReal =
      ∫ x, if p x then ∏ i,effectiveDeadlineTail (ν i) (effectiveDeadlineMerge (l x i) (r x i))
        else 0 ∂μ := by
  rw [Measure.prod_apply hEvent]
  rw [←integral_toReal (measurable_measure_prodMk_left hEvent).aemeasurable
    (Filter.Eventually.of_forall fun _=>measure_lt_top _ _)]
  apply integral_congr_ae
  filter_upwards [] with x
  change ((Measure.pi ν) {z : I→ℝ | p x ∧ ∀ i,z i∈effectiveDeadlineSet (l x i) ∧
    z i∈effectiveDeadlineSet (r x i)}).toReal = _
  by_cases hx : p x
  · simpa only [hx,true_and,ite_true] using effectiveDeadline_pi_mass ν (l x) (r x)
  · simp [hx]

#print axioms effective_marked_lifetime_rectangle_real
end
end JSP960.TrueFourCycle
