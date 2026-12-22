module

public import TrueFourCycleEffectiveSignedPrefixSpokeIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset
open scoped BigOperators Interval
noncomputable section

theorem effective_spoke_integral_exp_min {U V : ℝ} (hU : 0≤U) (hV : 0≤V) :
    (∫ z : ℝ×ℝ in Icc 0 U ×ˢ Icc 0 V,Real.exp (min z.1 z.2)) ≤
      min (V*(Real.exp U-1)) (U*(Real.exp V-1)) := by
  let μ := (volume : Measure ℝ).restrict (Icc 0 U)
  let ν := (volume : Measure ℝ).restrict (Icc 0 V)
  have hSet : IsCompact (Icc (0:ℝ) U ×ˢ Icc (0:ℝ) V) := isCompact_Icc.prod isCompact_Icc
  have hProd : (volume : Measure (ℝ×ℝ)).restrict (Icc 0 U ×ˢ Icc 0 V)=μ.prod ν := by
    rw [Measure.prod_restrict]; rfl
  have hMin : Integrable (fun z : ℝ×ℝ=>Real.exp (min z.1 z.2)) (μ.prod ν) := by
    rw [←hProd]
    exact (Real.continuous_exp.comp (continuous_fst.min continuous_snd)).continuousOn.integrableOn_compact hSet
  have hExpU : Integrable Real.exp μ := Real.continuous_exp.continuousOn.integrableOn_compact isCompact_Icc
  have hExpV : Integrable Real.exp ν := Real.continuous_exp.continuousOn.integrableOn_compact isCompact_Icc
  have hEU : ∫ x,Real.exp x ∂μ = Real.exp U-1 := by
    change (∫ x in Icc 0 U,Real.exp x)=_
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hU,integral_exp,Real.exp_zero]
  have hEV : ∫ x,Real.exp x ∂ν = Real.exp V-1 := by
    change (∫ x in Icc 0 V,Real.exp x)=_
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hV,integral_exp,Real.exp_zero]
  have h1U : ∫ _ : ℝ,(1:ℝ) ∂μ = U := by simp [μ,Measure.real,Real.volume_Icc,hU]
  have h1V : ∫ _ : ℝ,(1:ℝ) ∂ν = V := by simp [ν,Measure.real,Real.volume_Icc,hV]
  rw [hProd]
  apply le_min
  · have hh := integral_mono_ae hMin (Integrable.mul_prod hExpU
        (integrable_const (1:ℝ) : Integrable (fun _ : ℝ=>(1:ℝ)) ν))
        (Filter.Eventually.of_forall fun z=>by
          simpa only [mul_one] using Real.exp_le_exp.mpr (min_le_left z.1 z.2))
    rw [integral_prod_mul (μ:=μ) (ν:=ν) Real.exp (fun _=>(1:ℝ)),hEU,h1V] at hh
    exact hh.trans_eq (mul_comm _ _)
  · have hh := integral_mono_ae hMin (Integrable.mul_prod
        (integrable_const (1:ℝ) : Integrable (fun _ : ℝ=>(1:ℝ)) μ) hExpV)
        (Filter.Eventually.of_forall fun z=>by
          simpa only [one_mul] using Real.exp_le_exp.mpr (min_le_right z.1 z.2))
    rwa [integral_prod_mul (μ:=μ) (ν:=ν) (fun _=>(1:ℝ)) Real.exp,h1U,hEV] at hh

#print axioms effective_spoke_integral_exp_min
end
end JSP960.TrueFourCycle

