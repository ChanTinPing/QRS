module

public import TrueFourCycleEffectiveSignedResourceProxyPositiveMarkSeries
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open scoped Interval BigOperators
noncomputable section

theorem effective_proxy_positive_spoke_boundary (s : Finset ℕ) {U V α : ℝ}
    (hU : 0≤U) (hV : 0≤V) (hα : 1≤α) :
    (∫ y in (0:ℝ)..V,Real.exp (min U y)*
      (∑ j∈s,(α*(V-y))^j/(j.factorial:ℝ)))≤Real.exp (α*(U+V)) := by
  let f := fun y=>Real.exp (min U y)*(∑ j∈s,(α*(V-y))^j/(j.factorial:ℝ))
  let g := fun y=>Real.exp (α*(U+V))*Real.exp (-y)
  have hf : Continuous f := by
    unfold f
    refine (Real.continuous_exp.comp (continuous_const.min continuous_id)).mul
      (continuous_finsetSum _ fun j _=>?_ )
    fun_prop
  have hg : Continuous g := continuous_const.mul (Real.continuous_exp.comp continuous_neg)
  have h (y : ℝ) (hy : y∈Icc 0 V) : f y≤g y := by
    have hβ : 0≤α*(V-y) := mul_nonneg (zero_le_one.trans hα) (sub_nonneg.mpr hy.2)
    have H : (∑ j∈s,(α*(V-y))^j/(j.factorial:ℝ))≤Real.exp (α*(V-y)) := by
      rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
      exact (Real.summable_pow_div_factorial _).sum_le_tsum s (fun i _=>by positivity)
    unfold f g
    refine (mul_le_mul_of_nonneg_left H (Real.exp_nonneg _)).trans ?_
    rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
    nlinarith only [min_le_left U y,mul_nonneg (sub_nonneg.mpr hα) hy.1,
      mul_nonneg (sub_nonneg.mpr hα) hU]
  refine (intervalIntegral.integral_mono_on hV (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) h).trans ?_
  have hI : (∫ x in (0:ℝ)..V,Real.exp (-x))=1-Real.exp (-V) := by
    have hE (t : ℝ) : HasDerivAt (fun x:ℝ=>-Real.exp (-x)) (Real.exp (-t)) t := by
      change HasDerivAt (-(fun x : ℝ => Real.exp (-x))) _ t
      simpa using ((hasDerivAt_id t).neg.exp.neg)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _=>hE t) ((Real.continuous_exp.comp continuous_neg).intervalIntegrable _ _)]
    simp [sub_eq_add_neg,add_comm]
  unfold g
  rw [intervalIntegral.integral_const_mul,hI]
  exact mul_le_of_le_one_right (Real.exp_nonneg _) (by linarith [Real.exp_nonneg (-V)])

#print axioms effective_proxy_positive_spoke_boundary
end
end JSP960.TrueFourCycle
