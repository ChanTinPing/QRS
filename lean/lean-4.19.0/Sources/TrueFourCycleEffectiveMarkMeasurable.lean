module

public import TrueFourCycleEffectiveMarkedKernel
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset
open scoped BigOperators
noncomputable section

theorem effective_offLifetimeTail_measurable (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Measurable (offLifetimeTail ν) := by
  refine Antitone.measurable ?_
  intro x y h
  exact ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (Ioi_subset_Ioi h))

theorem effective_ordered_prefix_measurable {L : ℕ} (k : ℕ) (t : ℝ) :
    MeasurableSet {m : Fin L→ℝ | EffectiveOrderedMarkPrefix m k t} := by
  change MeasurableSet ({m : Fin L→ℝ | ∀ j : Fin L,j.val<k→m j<t} ∩
    {m | ∀ i j : Fin L,i.val<j.val→j.val<k→m j < m i})
  apply MeasurableSet.inter
  · simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    by_cases h : j.val<k
    · have hM : MeasurableSet {m : Fin L→ℝ | m j<t} :=
        measurableSet_lt (measurable_pi_apply j) measurable_const
      simpa only [h,true_implies,Set.iInter_true] using hM
    · simp [h]
  · simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    by_cases h₁ : i.val<j.val
    · by_cases h₂ : j.val<k
      · have hM : MeasurableSet {m : Fin L→ℝ | m j < m i} :=
          measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
        simpa only [h₁,h₂,true_implies,Set.iInter_true] using hM
      · simp [h₂]
    · simp [h₁]

theorem effective_ordered_reflected_prefix_measurable {L : ℕ} (k : ℕ) (t : ℝ) :
    MeasurableSet {m : Fin L→ℝ | EffectiveOrderedMarkPrefix (fun i=>m i.rev) k t} := by
  exact (effective_ordered_prefix_measurable (L:=L) k t).preimage
    (Measurable.of_eval fun i=>measurable_pi_apply i.rev)

theorem effective_left_tail_mark_measurable {L : ℕ} (k : ℕ) (t : ℝ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (i : EffectivePathLifeKey L) :
    Measurable (fun m=>effectiveDeadlineTail ν (effectiveLeftDeadline m k t i)) := by
  cases i with
  | inl i =>
    by_cases h0 : i.val=0
    · simp only [effectiveLeftDeadline,dite_eq_left h0]
      exact measurable_const
    · by_cases hi : i.val≤k
      · simp only [effectiveLeftDeadline,dite_eq_right h0,ite_eq_left hi]
        exact (effective_offLifetimeTail_measurable ν).comp (measurable_pi_apply _)
      · simp only [effectiveLeftDeadline,dite_eq_right h0,ite_eq_right hi]
        exact measurable_const
  | inr i =>
    by_cases hi : i.val<k
    · simp only [effectiveLeftDeadline,ite_eq_left hi]
      exact (effective_offLifetimeTail_measurable ν).comp (measurable_pi_apply i)
    · simp only [effectiveLeftDeadline,ite_eq_right hi]
      exact measurable_const

theorem effective_right_tail_mark_measurable {L : ℕ} (k : ℕ) (t : ℝ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (i : EffectivePathLifeKey L) :
    Measurable (fun m=>effectiveDeadlineTail ν (effectiveRightDeadline m k t i)) := by
  exact (effective_left_tail_mark_measurable k t ν (effectivePathLifeRev i)).comp
    (Measurable.of_eval fun j=>measurable_pi_apply j.rev)

#print axioms effective_ordered_prefix_measurable
#print axioms effective_right_tail_mark_measurable
end
end JSP960.TrueFourCycle
