module

public import TrueFourCycleEffectiveSignedResourceProxyPathPositiveBoundaryBudget
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset Set
open scoped Interval BigOperators
noncomputable section

/-- A retained empty-arm boundary pays only one phase integration.
The whole set of remaining arm lengths costs at most U e^U (with
near-unit row/survival inflation accounted separately). -/
theorem effective_proxy_positive_boundary_phase_sum (S : Finset ℕ)
    {U : ℝ} (hU : 0≤U) :
    (∫ x in (0:ℝ)..U,Real.exp x*
      (∑ p∈S,(U-x)^p/(p.factorial:ℝ)))≤U*Real.exp U := by
  let f := fun x=>Real.exp x*(∑ p∈S,(U-x)^p/(p.factorial:ℝ))
  have hf : Continuous f := by
    unfold f
    refine Real.continuous_exp.mul (continuous_finset_sum _ fun p _=>?_)
    fun_prop
  have h (x : ℝ) (hx : x∈Icc (0:ℝ) U) : f x≤Real.exp U := by
    have H : (∑ p∈S,(U-x)^p/(p.factorial:ℝ))≤Real.exp (U-x) := by
      rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
      exact (Real.summable_pow_div_factorial _).sum_le_tsum S
        (fun p _=>div_nonneg (pow_nonneg (sub_nonneg.mpr hx.2) _) (by positivity))
    unfold f
    calc
      _≤Real.exp x*Real.exp (U-x) := mul_le_mul_of_nonneg_left H (Real.exp_nonneg _)
      _=_ := by rw [←Real.exp_add,show x+(U-x)=U by ring]
  calc
    _≤∫ x in (0:ℝ)..U,Real.exp U :=
      intervalIntegral.integral_mono_on hU (hf.intervalIntegrable _ _)
        ((continuous_const).intervalIntegrable _ _) h
    _=_ := by simp [intervalIntegral.integral_const,smul_eq_mul]

#print axioms effective_proxy_positive_boundary_phase_sum
end
end JSP960.TrueFourCycle
