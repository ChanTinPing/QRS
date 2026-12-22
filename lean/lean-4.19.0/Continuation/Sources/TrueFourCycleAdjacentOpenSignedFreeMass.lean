module

-- Source-only: unrestricted free-endpoint signed mass, with no occupied closing letter.
public import TrueFourCycleEffectiveAnchorEntrySum
public import TrueFourCycleEffectiveSignedPrefixSpokeCentre
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Matrix Set intervalIntegral
open scoped BigOperators Interval
noncomputable section

theorem adjacent_equal_phase_exp_min_integral_le {U : ℝ} (hU : 0≤U) :
    (∫ z : ℝ×ℝ in Icc 0 U ×ˢ Icc 0 U,Real.exp (min z.1 z.2))≤4*Real.exp U := by
  let μ := (volume : Measure ℝ).restrict (Icc 0 U)
  let f (x : ℝ) := Real.exp (x/2)
  have hSet : IsCompact (Icc (0:ℝ) U ×ˢ Icc (0:ℝ) U) := isCompact_Icc.prod isCompact_Icc
  have hProd : (volume : Measure (ℝ×ℝ)).restrict (Icc 0 U ×ˢ Icc 0 U)=μ.prod μ := by
    rw [Measure.prod_restrict]; rfl
  have hf : Continuous f := Real.continuous_exp.comp (continuous_id.div_const _)
  have hfInt : Integrable f μ := hf.continuousOn.integrableOn_compact isCompact_Icc
  have hMin : Integrable (fun z : ℝ×ℝ=>Real.exp (min z.1 z.2)) (μ.prod μ) := by
    rw [←hProd]
    exact (Real.continuous_exp.comp (continuous_fst.min continuous_snd)).continuousOn.integrableOn_compact hSet
  have hProdInt : Integrable (fun z : ℝ×ℝ=>f z.1*f z.2) (μ.prod μ) :=
    Integrable.mul_prod hfInt hfInt
  have hComp := integral_mono_ae hMin hProdInt
    (Filter.Eventually.of_forall (fun z : ℝ×ℝ=>by
      change Real.exp (min z.1 z.2)≤Real.exp (z.1/2)*Real.exp (z.2/2)
      rw [←Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [min_le_left z.1 z.2,min_le_right z.1 z.2])))
  have hI : ∫ x,f x ∂μ = 2*(Real.exp (U/2)-1) := by
    change (∫ x in Icc 0 U,Real.exp (x/2))=_
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hU,
      intervalIntegral.integral_comp_div Real.exp (by norm_num : (2:ℝ)≠0),integral_exp]
    norm_num [smul_eq_mul]
  rw [hProd]
  refine hComp.trans ?_
  rw [integral_prod_mul,hI]
  have hExp : 1≤Real.exp (U/2) := Real.one_le_exp_iff.mpr (by positivity)
  have he : Real.exp (U/2)*Real.exp (U/2)=Real.exp U := by
    rw [←Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ (2*Real.exp (U/2))*(2*Real.exp (U/2)) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
    _ = _ := by nlinarith only [he]

section
variable {I : Type*} [Fintype I]

theorem adjacent_open_spoke_equal_phase_entry_sum
    (E₁ E₂ : ℝ→Matrix I I ℝ) (C : ℝ×ℝ→Matrix I I ℝ) {U P Q M : ℝ}
    (hU : 0≤U) (hP : 0≤P) (hQ : 0≤Q) (hM : 0≤M)
    (h1 : Continuous E₁) (h2 : Continuous E₂) (hC : Continuous C)
    (hCol1 : ∀ s∈Icc 0 U,∀ i,columnAbs (E₁ s) i≤P)
    (hCol2 : ∀ s∈Icc 0 U,∀ i,columnAbs (E₂ s) i≤Q)
    (hCentre : ∀ z∈Icc 0 U ×ˢ Icc 0 U,
      effectiveEntryAbsSum (C z)≤M*Real.exp (min z.1 z.2)) :
    effectiveEntryAbsSum (effectiveEntryIntegral
      ((volume : Measure (ℝ×ℝ)).restrict (Icc 0 U ×ˢ Icc 0 U))
      (fun z=>E₁ z.1*C z*(E₂ z.2)ᵀ))≤(P*Q)*M*(4*Real.exp U) := by
  let S := Icc (0:ℝ) U ×ˢ Icc (0:ℝ) U
  let μ := (volume : Measure (ℝ×ℝ)).restrict S
  let R (z : ℝ×ℝ) := (E₂ z.2)ᵀ
  have hTr : Continuous (fun X : Matrix I I ℝ=>Xᵀ) :=
    continuous_pi (fun i=>continuous_pi (fun j=>(continuous_apply i).comp (continuous_apply j)))
  have hX : Continuous (fun z=>E₁ z.1*C z*R z) :=
    ((h1.comp continuous_fst).mul hC).mul (hTr.comp (h2.comp continuous_snd))
  have hScalar : Continuous (fun z : ℝ×ℝ=>M*Real.exp (min z.1 z.2)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_fst.min continuous_snd))
  have hAE : ∀ᵐ z ∂μ,z∈S := ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  have hBound := effective_anchor_entry_sum_integral μ (fun z=>E₁ z.1) C R
    (fun z=>M*Real.exp (min z.1 z.2))
    (hScalar.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)) hP hQ
    (fun i j=>((continuous_apply j).comp ((continuous_apply i).comp hX)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc))
    (by
      filter_upwards [hAE] with z hz
      exact ⟨hCol1 z.1 hz.1,fun i=>hCol2 z.2 hz.2 i,hCentre z hz⟩)
  refine hBound.trans ?_
  rw [MeasureTheory.integral_const_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_left (adjacent_equal_phase_exp_min_integral_le hU)
    (mul_nonneg (mul_nonneg hP hQ) hM)

theorem adjacent_open_face_equal_phase_entry_sum
    (E₁ E₂ C : ℝ→Matrix I I ℝ) {U P Q M : ℝ}
    (hU : 0≤U) (hP : 0≤P) (hQ : 0≤Q) (hM : 0≤M)
    (h1 : Continuous E₁) (h2 : Continuous E₂) (hC : Continuous C)
    (hCol1 : ∀ s∈Icc 0 U,∀ i,columnAbs (E₁ s) i≤P)
    (hCol2 : ∀ s∈Icc 0 U,∀ i,columnAbs (E₂ s) i≤Q)
    (hCentre : ∀ s∈Icc 0 U,effectiveEntryAbsSum (C s)≤M*Real.exp s) :
    effectiveEntryAbsSum (effectiveEntryIntegral ((volume : Measure ℝ).restrict (Icc 0 U))
      (fun s=>E₁ s*C s*(E₂ s)ᵀ))≤(P*Q)*M*Real.exp U := by
  let μ := (volume : Measure ℝ).restrict (Icc 0 U)
  let R (s : ℝ) := (E₂ s)ᵀ
  have hTr : Continuous (fun X : Matrix I I ℝ=>Xᵀ) :=
    continuous_pi (fun i=>continuous_pi (fun j=>(continuous_apply i).comp (continuous_apply j)))
  have hF : Continuous (fun s=>E₁ s*C s*R s) := (h1.mul hC).mul (hTr.comp h2)
  have hScalar : Continuous (fun s : ℝ=>M*Real.exp s) := continuous_const.mul Real.continuous_exp
  have hAE : ∀ᵐ s ∂μ,s∈Icc 0 U := ae_restrict_mem measurableSet_Icc
  have hBound := effective_anchor_entry_sum_integral μ E₁ C R
    (fun s=>M*Real.exp s) (hScalar.continuousOn.integrableOn_compact isCompact_Icc) hP hQ
    (fun i j=>((continuous_apply j).comp ((continuous_apply i).comp hF)).continuousOn.integrableOn_compact
      isCompact_Icc)
    (by filter_upwards [hAE] with s hs
        exact ⟨hCol1 s hs,fun i=>hCol2 s hs i,hCentre s hs⟩)
  have hEval : ∫ s,Real.exp s ∂μ=Real.exp U-1 := by
    change (∫ s in Icc 0 U,Real.exp s)=_
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hU,integral_exp,Real.exp_zero]
  refine hBound.trans ?_
  rw [MeasureTheory.integral_const_mul,hEval,←mul_assoc]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (mul_nonneg (mul_nonneg hP hQ) hM)

end

#print axioms adjacent_equal_phase_exp_min_integral_le
#print axioms adjacent_open_spoke_equal_phase_entry_sum
#print axioms adjacent_open_face_equal_phase_entry_sum
end
end JSP960.TrueFourCycle
