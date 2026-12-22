module

public import TrueFourCycleEffectiveSharedFactorFactorialTail
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open scoped Interval BigOperators
noncomputable section

/-- The finite absolute marked-sector generating function. A per-anchor
two-step loss may be put outside this integral, since it was uniform
over the two arm lengths before summation. -/
theorem effective_proxy_positive_mark_series (s t : Finset ℕ)
    {U V α : ℝ} (hU : 0≤U) (hV : 0≤V) (hα : 1≤α) :
    (∫ x in (0:ℝ)..min U V,Real.exp x*
      (∑ p∈s ×ˢ t,α^(p.1+p.2)*effectiveFactorialLengthWeight (U-x) (V-x) p))≤
      Real.exp (α*(U+V)) := by
  let R := min U V
  have hR : 0≤R := le_min hU hV
  let f := fun x=>Real.exp x*
      (∑ p∈s ×ˢ t,α^(p.1+p.2)*effectiveFactorialLengthWeight (U-x) (V-x) p)
  have hf : Continuous f := by
    unfold f
    refine Real.continuous_exp.mul (continuous_finsetSum _ fun p _=>?_ )
    unfold effectiveFactorialLengthWeight
    fun_prop
  let g := fun x=>Real.exp (α*(U+V))*Real.exp (-x)
  have hg : Continuous g := continuous_const.mul (Real.continuous_exp.comp continuous_neg)
  have H (x : ℝ) (hx : x∈Icc 0 R) : f x ≤ g x := by
    have h' := effective_rectangular_genfun_factorial s t (B:=α)
      (sub_nonneg.mpr (hx.2.trans (min_le_left _ _))) (sub_nonneg.mpr (hx.2.trans (min_le_right _ _)))
      (zero_le_one.trans hα)
    refine (mul_le_mul_of_nonneg_left h' (Real.exp_nonneg _)).trans ?_
    unfold g
    rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hα) hx.1]
  refine (intervalIntegral.integral_mono_on hR (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) H).trans ?_
  have hI : (∫ x in (0:ℝ)..R,Real.exp (-x))=1-Real.exp (-R) := by
    have hE (t : ℝ) : HasDerivAt (fun x:ℝ=>-Real.exp (-x)) (Real.exp (-t)) t := by
      have hNeg : HasDerivAt (fun x : ℝ => -x) (-1) t := (hasDerivAt_id t).neg
      convert hNeg.exp.neg using 1
      simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _=>hE t) ((Real.continuous_exp.comp continuous_neg).intervalIntegrable _ _)]
    simp [sub_eq_add_neg,add_comm]
  unfold g
  rw [intervalIntegral.integral_const_mul,hI]
  exact mul_le_of_le_one_right (Real.exp_nonneg _) (by linarith [Real.exp_nonneg (-R)])

#print axioms effective_proxy_positive_mark_series
end
end JSP960.TrueFourCycle
