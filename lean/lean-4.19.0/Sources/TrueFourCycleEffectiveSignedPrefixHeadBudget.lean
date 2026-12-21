module

public import TrueFourCycleEffectiveSignedPrefixHeadCap
public import TrueFourCycleEffectiveDysonJointClock
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Matrix Set Finset
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def effectiveHeadBudget (C a b : ℝ) (k : ℕ) : ℝ :=
  ∑ l ∈ Finset.range k, (C*(b-a))^l/(l.factorial:ℝ)

theorem effective_left_head_two_marginals
    (F : ℝ→EffectiveEucEnd I) (hF : Continuous F) (k : ℕ)
    {a b C : ℝ} (hab : a≤b) (hC : 0≤C)
    (h : ∀ t,effectiveTwoMarginals (F t) C) :
    let A := effectiveArmHead F false k a b
    (∀ i,rowAbs A i≤effectiveHeadBudget C a b k) ∧
      ∀ j,columnAbs A j≤effectiveHeadBudget C a b k := by
  unfold effectiveArmHead effectiveHeadBudget
  simp_rw [effective_ordered_evolution_at_start]
  exact effective_tm_finset (Finset.range k) _ _
    (fun l _=>effective_left_unit_dyson_marginals F hF l hab hC h)

theorem effective_head_budget_nonneg {C a b : ℝ} (hC : 0≤C) (hab : a≤b) (k : ℕ) :
    0≤effectiveHeadBudget C a b k := by
  unfold effectiveHeadBudget
  exact Finset.sum_nonneg fun l _=>div_nonneg (pow_nonneg
    (mul_nonneg hC (sub_nonneg.mpr hab)) _) (by positivity)

theorem effective_arm_head_joint_continuous
    (F : ℝ→EffectiveEucEnd I) (hF : Continuous F) (right : Bool) (k : ℕ) :
    Continuous (fun z : ℝ×ℝ=>effectiveArmHead F right k z.1 z.2) := by
  unfold effectiveArmHead
  simp_rw [effective_ordered_evolution_at_start]
  exact effective_operator_matrix_continuous.comp (continuous_finset_sum _ (fun l _=>
    effective_ordered_dyson_joint_continuous right F _ hF continuous_const l))

theorem effective_arm_total_joint_continuous
    (F : ℝ→EffectiveEucEnd I) (hF : Continuous F) (right : Bool)
    {B : ℝ} (hB : 0≤B) (hFb : ∀ t,‖F t‖≤B) :
    Continuous (fun z : ℝ×ℝ=>effectiveArmTotal F right z.1 z.2) :=
  effective_operator_matrix_continuous.comp (effective_ordered_evolution_joint_continuous right F hF hB hFb)

#print axioms effective_left_head_two_marginals
end
end JSP960.TrueFourCycle

