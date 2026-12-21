module

public import TrueFourCycleEffectiveDysonMarginals
public import TrueFourCycleEffectiveDuhamelPower
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Set
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- A fixed J suffices as soon as the normalized time horizon times the
true operator discrepancy has a negative power bound. The row budget
is polynomial in the time horizon, not exponential in it. -/
theorem effective_dyson_marginals_fixed_depth
    (right : Bool) (R : ℝ→EffectiveEucEnd I) (hR : Continuous R)
    {a b C r δ n γ : ℝ} (hab : a≤b) (hC : 0≤C) (hr : 0≤r) (hδ : 0≤δ)
    (hW : ∀ t,‖(effectiveFlatProjection : EffectiveEucEnd I)+R t‖≤C)
    (hRr : ∀ t∈Icc a b,effectiveTwoMarginals (R t) r)
    (hRδ : ∀ t∈Icc a b,‖R t‖≤δ) {J : ℕ} (hJ : 1≤γ*(J:ℝ))
    (hn : 1≤n) (hnI : (Fintype.card I : ℝ)≤n)
    (hPower : (b-a)*δ≤n^(-γ)) (hSmall : (b-a)*δ≤Real.log 2) :
    effectiveTwoMarginals
      (effectiveOrderedEvolution (A:=EffectiveEucEnd I) right a (fun t=>effectiveFlatProjection+R t) b)
      (2*(J:ℝ)*(1+2*(b-a)*r)^J+2) := by
  apply effective_tm_mono _
    (effective_dyson_two_marginals right R hR hab hC hr hδ hW hRr hRδ J)
  have hDiff : 0≤b-a := sub_nonneg.mpr hab
  have hBase : 0≤2*(b-a)*r := by positivity
  have hMain : (∑ k∈Finset.range J,(2*(b-a)*r)^k*2)≤2*(J:ℝ)*(1+2*(b-a)*r)^J := by
    calc
      _ ≤ ∑ _k∈Finset.range J,(1+2*(b-a)*r)^J*2 := by
        apply Finset.sum_le_sum
        intro k hk
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        exact (pow_le_pow_left₀ hBase (by linarith) _).trans
          (pow_le_pow_right₀ (by linarith) (Finset.mem_range.mp hk).le)
      _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring
  have hnRoot : Real.sqrt (Fintype.card I : ℝ)≤n := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith,hnI.trans (by nlinarith)⟩
  have hRem := effective_duhamel_power_absorbs_dimension hn hJ hnRoot
    (mul_nonneg hDiff hδ) hPower
  have hExp : Real.exp (δ*(b-a))≤2 := by
    rw [mul_comm δ]
    exact (Real.exp_le_exp.mpr hSmall).trans_eq (Real.exp_log (by norm_num))
  have hRem' : Real.sqrt (Fintype.card I : ℝ) *
      (((b-a)*δ)^J*Real.exp (δ*(b-a)))≤2 := by
    rw [←mul_assoc]
    exact (mul_le_mul hRem hExp (Real.exp_nonneg _) zero_le_one).trans_eq (by ring)
  exact add_le_add hMain hRem'

#print axioms effective_dyson_marginals_fixed_depth
end
end JSP960.TrueFourCycle
