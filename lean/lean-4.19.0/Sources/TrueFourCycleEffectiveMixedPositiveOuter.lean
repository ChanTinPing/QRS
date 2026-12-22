module

public import TrueFourCycleEffectiveDuplicateOccupiedLongArms
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Set MeasureTheory Finset intervalIntegral
open scoped BigOperators Interval
noncomputable section

theorem effective_half_exp_integral {U : ℝ} (hU : 0≤U) :
    (∫ x in Icc 0 U,Real.exp (-(x/2))) = 2*(1-Real.exp (-(U/2))) := by
  let c : ℝ := -(1/2)
  have hf (x : ℝ) : HasDerivAt (fun t : ℝ=>c*t) c x := by
    simpa using (hasDerivAt_id x).const_mul c
  have h := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=U)
    (f:=fun x=>c*x) (f':=fun _=>c) (g:=Real.exp) (fun x _=>hf x)
    continuous_const.continuousOn Real.continuous_exp
  have hEq : (fun x : ℝ=>Real.exp (c*x)*c)=(fun x=> c*Real.exp (-(x/2))) := by
    funext x
    rw [show c*x=-(x/2) by unfold c; ring,mul_comm]
  change (∫ x in (0:ℝ)..U,Real.exp (c*x)*c)=_ at h
  rw [hEq,intervalIntegral.integral_const_mul] at h
  simp only [mul_zero,integral_exp,Real.exp_zero,show c*U=-(U/2) by unfold c; ring] at h
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hU]
  unfold c at h
  linarith

theorem effective_mixed_positive_spoke_exp_rectangle {U V : ℝ} (hU : 0≤U) (hV : 0≤V) :
    (∫ z : ℝ×ℝ in Icc 0 U ×ˢ Icc 0 V,
      Real.exp (U-z.1)*Real.exp (V-z.2)*Real.exp (min z.1 z.2)) ≤
      4*Real.exp (U+V) := by
  let μ := (volume : Measure ℝ).restrict (Icc 0 U)
  let ν := (volume : Measure ℝ).restrict (Icc 0 V)
  have hK : IsCompact (Icc (0:ℝ) U ×ˢ Icc (0:ℝ) V) := isCompact_Icc.prod isCompact_Icc
  have hProd : (volume : Measure (ℝ×ℝ)).restrict (Icc 0 U ×ˢ Icc 0 V)=μ.prod ν := by
    rw [Measure.prod_restrict]; rfl
  let e := fun x : ℝ=>Real.exp (-(x/2))
  have hC : Continuous e := Real.continuous_exp.comp ((continuous_id.div_const _).neg)
  have hIμ : Integrable e μ := hC.continuousOn.integrableOn_compact isCompact_Icc
  have hIν : Integrable e ν := hC.continuousOn.integrableOn_compact isCompact_Icc
  have hE : Continuous (fun z : ℝ×ℝ=>
      Real.exp (U-z.1)*Real.exp (V-z.2)*Real.exp (min z.1 z.2)) :=
    (((Real.continuous_exp.comp (continuous_const.sub continuous_fst)).mul
      (Real.continuous_exp.comp (continuous_const.sub continuous_snd))).mul
      (Real.continuous_exp.comp (continuous_fst.min continuous_snd)))
  have hI : Integrable (fun z : ℝ×ℝ=>Real.exp (U-z.1)*Real.exp (V-z.2)*Real.exp (min z.1 z.2))
      (μ.prod ν) := by rw [←hProd]; exact hE.continuousOn.integrableOn_compact hK
  rw [hProd]
  have h := integral_mono_ae hI ((hIμ.mul_prod hIν).const_mul (Real.exp (U+V)))
    (Filter.Eventually.of_forall fun z=>by
      change Real.exp (U-z.1)*Real.exp (V-z.2)*Real.exp (min z.1 z.2) ≤
        Real.exp (U+V)*(Real.exp (-(z.1/2))*Real.exp (-(z.2/2)))
      simp only [←Real.exp_add,Real.exp_le_exp]
      rcases le_total z.1 z.2 with h|h <;> simp only [min_eq_left h,min_eq_right h] <;> linarith)
  rw [MeasureTheory.integral_const_mul,integral_prod_mul (μ:=μ) (ν:=ν) e e] at h
  have hμ : ∫ x,e x ∂μ = 2*(1-Real.exp (-(U/2))) := effective_half_exp_integral hU
  have hν : ∫ x,e x ∂ν = 2*(1-Real.exp (-(V/2))) := effective_half_exp_integral hV
  rw [hμ,hν] at h
  rw [mul_comm (4:ℝ)]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _))
  have h₁ : 0≤1-Real.exp (-(U/2)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have h₂ : 0≤1-Real.exp (-(V/2)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  nlinarith only [h₁,h₂,mul_nonneg (Real.exp_nonneg (-(U/2))) h₂,
    Real.exp_nonneg (-(V/2))]

#print axioms effective_mixed_positive_spoke_exp_rectangle
end
end JSP960.TrueFourCycle

