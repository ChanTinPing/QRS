module

public import TrueFourCycleEffectiveMarkMeasurable
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset
open scoped BigOperators
noncomputable section

theorem effective_deadline_tail_bounds (ν : Measure ℝ) [IsProbabilityMeasure ν] (p : Option ℝ) :
    0≤effectiveDeadlineTail ν p ∧ effectiveDeadlineTail ν p≤1 := by
  refine ⟨ENNReal.toReal_nonneg,?_⟩
  unfold effectiveDeadlineTail
  have h : ν (effectiveDeadlineSet p)≤1 :=
    (measure_mono (subset_univ _)).trans_eq measure_univ
  exact_mod_cast ENNReal.toReal_mono (by norm_num : (1:ENNReal)≠⊤) h

theorem effective_deadline_tail_merge_min (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (a b : Option ℝ) :
    effectiveDeadlineTail ν (effectiveDeadlineMerge a b)=
      min (effectiveDeadlineTail ν a) (effectiveDeadlineTail ν b) := by
  have hOne : effectiveDeadlineTail ν none=1 := by simp [effectiveDeadlineTail,effectiveDeadlineSet]
  cases a with
  | none => rw [effectiveDeadlineMerge,hOne,min_eq_right (effective_deadline_tail_bounds ν b).2]
  | some a =>
    cases b with
    | none => simp [effectiveDeadlineMerge,hOne,min_eq_left (effective_deadline_tail_bounds ν (some a)).2]
    | some b =>
      have hOrd {x y : ℝ} (h : x≤y) :
          effectiveDeadlineTail ν (some y)≤effectiveDeadlineTail ν (some x) :=
        ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (Ioi_subset_Ioi h))
      rcases le_total a b with h|h
      · rw [effectiveDeadlineMerge,max_eq_right h,min_eq_right (hOrd h)]
      · rw [effectiveDeadlineMerge,max_eq_left h,min_eq_left (hOrd h)]

theorem effective_left_mark_weight_measurable {L : ℕ} (ν : EffectivePathLifeKey L→Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (k : ℕ) (t : ℝ) :
    Measurable (effectiveLeftMarkWeight ν k t) := by
  unfold effectiveLeftMarkWeight
  refine Measurable.ite (effective_ordered_prefix_measurable k t) ?_ measurable_const
  exact Finset.measurable_prod _ (fun i _=>effective_left_tail_mark_measurable k t (ν i) i)

theorem effective_right_mark_weight_measurable {L : ℕ} (ν : EffectivePathLifeKey L→Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (k : ℕ) (t : ℝ) :
    Measurable (effectiveRightMarkWeight ν k t) := by
  unfold effectiveRightMarkWeight
  refine Measurable.ite (effective_ordered_reflected_prefix_measurable k t) ?_ measurable_const
  exact Finset.measurable_prod _ (fun i _=>effective_right_tail_mark_measurable k t (ν i) i)

theorem effective_joint_mark_weight_measurable {L : ℕ} (ν : EffectivePathLifeKey L→Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (k l : ℕ) (t s : ℝ) :
    Measurable (effectiveJointMarkWeight ν k l t s) := by
  unfold effectiveJointMarkWeight
  refine Measurable.ite ((effective_ordered_prefix_measurable k t).inter
    (effective_ordered_reflected_prefix_measurable l s)) ?_ measurable_const
  simp_rw [effective_deadline_tail_merge_min]
  exact Finset.measurable_prod _ (fun i _=>(effective_left_tail_mark_measurable k t (ν i) i).min
    (effective_right_tail_mark_measurable l s (ν i) i))

#print axioms effective_joint_mark_weight_measurable
end
end JSP960.TrueFourCycle
