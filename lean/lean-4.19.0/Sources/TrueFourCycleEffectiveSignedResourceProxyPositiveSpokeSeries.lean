module

public import TrueFourCycleEffectiveSignedResourceProxyPositiveMarkSeries
public import TrueFourCycleEffectiveMixedPositiveOuter
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open scoped Interval BigOperators
noncomputable section

set_option maxHeartbeats 3200000 in
/-- Two-arrival shared-spoke series after positive rooted counting;
removing any impossible length pairs only decreases the integrand. -/
theorem effective_proxy_positive_spoke_series (s t : Finset ℕ)
    {U V α : ℝ} (hU : 0≤U) (hV : 0≤V) (hα : 1≤α) :
    (∫ z : ℝ×ℝ in Icc 0 U ×ˢ Icc 0 V,Real.exp (min z.1 z.2)*
      (∑ p∈s ×ˢ t,α^(p.1+p.2)*effectiveFactorialLengthWeight (U-z.1) (V-z.2) p))≤
      4*Real.exp (α*(U+V)) := by
  let S := Icc (0:ℝ) U ×ˢ Icc (0:ℝ) V
  let f := fun (z : ℝ×ℝ)=>Real.exp (min z.1 z.2)*
    (∑ p∈s ×ˢ t,α^(p.1+p.2)*effectiveFactorialLengthWeight (U-z.1) (V-z.2) p)
  let g := fun (z : ℝ×ℝ)=>Real.exp ((α-1)*(U+V))*
      (Real.exp (U-z.1)*Real.exp (V-z.2)*Real.exp (min z.1 z.2))
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hf : Continuous f := by
    unfold f
    refine (Real.continuous_exp.comp (continuous_fst.min continuous_snd)).mul
      (continuous_finset_sum _ fun p _=>?_ )
    unfold effectiveFactorialLengthWeight
    fun_prop
  have hg : Continuous g := by
    unfold g
    exact continuous_const.mul (((Real.continuous_exp.comp (continuous_const.sub continuous_fst)).mul
      (Real.continuous_exp.comp (continuous_const.sub continuous_snd))).mul
      (Real.continuous_exp.comp (continuous_fst.min continuous_snd)))
  have hfg (z : ℝ×ℝ) (hz : z∈S) : f z≤g z := by
    have ht := effective_rectangular_genfun_factorial s t (B:=α)
      (sub_nonneg.mpr hz.1.2) (sub_nonneg.mpr hz.2.2) (zero_le_one.trans hα)
    apply (mul_le_mul_of_nonneg_left ht (Real.exp_nonneg _)).trans
    unfold g
    simp only [←Real.exp_add,Real.exp_le_exp]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hα) hz.1.1,mul_nonneg (sub_nonneg.mpr hα) hz.2.1]
  change (∫ z in S,f z)≤_
  refine (setIntegral_mono_on (hf.continuousOn.integrableOn_compact hS) (hg.continuousOn.integrableOn_compact hS)
    hS.measurableSet hfg).trans ?_
  unfold g
  rw [MeasureTheory.integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (effective_mixed_positive_spoke_exp_rectangle hU hV) (Real.exp_nonneg _)).trans_eq ?_
  rw [mul_left_comm,←Real.exp_add]
  congr 2
  ring

#print axioms effective_proxy_positive_spoke_series
end
end JSP960.TrueFourCycle
