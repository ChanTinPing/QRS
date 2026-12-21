module

public import TrueFourCycleEffectiveProbeSectorLaw
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset
open scoped BigOperators
noncomputable section

theorem effective_mark_comparator_for_disjoint_factor_prefixes {L k l : ℕ} (h : k+l≤L)
    (μ : Fin L→Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : EffectivePathLifeKey L→Measure ℝ) (t s : ℝ) :
    (∫ x, effectiveLeftMarkWeight ν k t x * effectiveRightMarkWeight ν l s x ∂Measure.pi μ) =
       (∫ x, effectiveLeftMarkWeight ν k t x ∂Measure.pi μ) *
       (∫ x, effectiveRightMarkWeight ν l s x ∂Measure.pi μ) := by
  classical
  refine effective_integral_mark_functions_from_disjoint_readsets μ (fun j=>j.val<k) _ _ ?_ ?_
  · intro x y hXY
    unfold effectiveLeftMarkWeight
    rw [propext (effective_mark_order_congr t hXY),effective_left_deadline_congr t hXY]
  · intro x y hXY
    have hRev (i : Fin L) (hi : i.val<l) : x i.rev=y i.rev := by
      apply hXY
      change ¬ i.rev.val < k
      rw [Fin.val_rev]
      omega
    unfold effectiveRightMarkWeight
    have hD : effectiveRightDeadline x l s=effectiveRightDeadline y l s := by
      funext i
      unfold effectiveRightDeadline
      rw [effective_left_deadline_congr s hRev]
    rw [propext (effective_mark_order_congr s hRev),hD]

theorem effective_disjoint_probe_lifetime_domains {L k l : ℕ} (h : k+l<L)
    (marks : Fin L→ℝ) (t s : ℝ) (i : EffectivePathLifeKey L) :
    effectiveLeftDeadline marks k t i=none ∨ effectiveRightDeadline marks l s i=none := by
  cases i with
  | inl i => rw [effective_left_spoke_none,effective_right_spoke_none]; omega
  | inr i => rw [effective_left_side_none,effective_right_side_none]; omega

theorem effective_joint_disjoint_weight {L k l : ℕ} (h : k+l<L) (t s : ℝ)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (x : Fin L→ℝ) :
    effectiveJointMarkWeight ν k l t s x=
      effectiveLeftMarkWeight ν k t x * effectiveRightMarkWeight ν l s x := by
  by_cases hx : EffectiveOrderedMarkPrefix x k t
  · by_cases hy : EffectiveOrderedMarkPrefix (fun i=>x i.rev) l s
    · simp only [effectiveJointMarkWeight,effectiveLeftMarkWeight,effectiveRightMarkWeight,
        hx,hy,and_self,if_true,←prod_mul_distrib]
      exact prod_congr rfl (fun i _=>effectiveDeadline_tail_disjoint
        (effective_disjoint_probe_lifetime_domains h x t s i))
    · simp [effectiveJointMarkWeight,effectiveLeftMarkWeight,effectiveRightMarkWeight,hx,hy]
  · simp [effectiveJointMarkWeight,effectiveLeftMarkWeight,effectiveRightMarkWeight,hx]

theorem effective_effective_probe_disjoint_probabilities_factor {L k l : ℕ}
    (h : k+l<L) (t s : ℝ) (μ : Fin L→Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] :
    let P := (Measure.pi μ).prod (Measure.pi ν)
    (P (EffectiveJointProbeEvent k l t s)).toReal =
      (P (EffectiveLeftProbeEvent k t)).toReal*(P (EffectiveRightProbeEvent l s)).toReal := by
  dsimp only
  rw [effective_probe_joint_probability_integral,effective_probe_left_probability_integral,
    effective_probe_right_probability_integral,←effective_mark_comparator_for_disjoint_factor_prefixes h.le]
  apply integral_congr_ae
  filter_upwards [] with x
  exact effective_joint_disjoint_weight h t s ν x

#print axioms effective_effective_probe_disjoint_probabilities_factor
end
end JSP960.TrueFourCycle
