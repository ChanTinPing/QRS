module

public import TrueFourCycleEffectiveShortOccupiedScalarArm
public import TrueFourCycleEffectiveShortOccupiedNativeWeighted
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset
open scoped BigOperators
noncomputable section

theorem effective_spoke_outer_abs_of_min {U V B : ℝ} (hU : 0≤U) (hV : 0≤V) (hB : 0≤B)
    (f : ℝ×ℝ→ℝ) (hf : Continuous f)
    (h : ∀ z∈Icc 0 U ×ˢ Icc 0 V,|f z|≤B*Real.exp (min z.1 z.2)) :
    |∫ z in Icc 0 U ×ˢ Icc 0 V,f z|≤B*min (V*(Real.exp U-1)) (U*(Real.exp V-1)) := by
  let s := Icc 0 U ×ˢ Icc 0 V
  have hs : IsCompact s := isCompact_Icc.prod isCompact_Icc
  have hI : Integrable f (volume.restrict s) := hf.continuousOn.integrableOn_compact hs
  have hE : Integrable (fun z : ℝ×ℝ=>Real.exp (min z.1 z.2)) (volume.restrict s) :=
    (Real.continuous_exp.comp (continuous_fst.min continuous_snd)).continuousOn.integrableOn_compact hs
  have hAbs : |∫ z in s,f z|≤∫ z in s,|f z| := by
    simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ:=volume.restrict s) f)
  refine hAbs.trans ?_
  refine (integral_mono_ae hI.abs (hE.const_mul B) ((ae_restrict_mem hs.measurableSet).mono h)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (effective_spoke_integral_exp_min hU hV) hB

theorem effective_short_spoke_word_absolute {p q : ℕ} (L : Fin p→ℝ→ℝ) (R : Fin q→ℝ→ℝ)
    (hL : ∀ i,Continuous (L i)) (hR : ∀ i,Continuous (R i))
    (l r : ℝ→ℝ) (hl : Continuous l) (hr : Continuous r)
    (M : ℝ×ℝ→ℝ) (hM : Continuous M) {U V C B : ℝ}
    (hU : 0≤U) (hV : 0≤V) (hC : 0≤C) (hB : 0≤B)
    (hLc : ∀ i t,|L i t|≤C) (hRc : ∀ i t,|R i t|≤C)
    (hlc : ∀ t,|l t|≤C) (hrc : ∀ t,|r t|≤C)
    (hMc : ∀ z∈Icc 0 U ×ˢ Icc 0 V,|M z|≤B*Real.exp (min z.1 z.2)) :
    |∫ z in Icc 0 U ×ˢ Icc 0 V,
      effectiveArmOrderedConvolution L z.1 U*l z.1*M z*r z.2*effectiveArmOrderedConvolution R z.2 V|≤
      (C^(p+q+2)*B*(U^p/(p.factorial:ℝ))*(V^q/(q.factorial:ℝ)))*
        min (V*(Real.exp U-1)) (U*(Real.exp V-1)) := by
  let A := C^(p+q+2)*B*(U^p/(p.factorial:ℝ))*(V^q/(q.factorial:ℝ))
  have hA : 0≤A := by unfold A; positivity
  have hL' : Continuous (fun z : ℝ×ℝ=>effectiveArmOrderedConvolution L z.1 U) :=
    (effective_arm_convolution_joint_continuous L hL).comp (continuous_fst.prodMk continuous_const)
  have hR' : Continuous (fun z : ℝ×ℝ=>effectiveArmOrderedConvolution R z.2 V) :=
    (effective_arm_convolution_joint_continuous R hR).comp (continuous_snd.prodMk continuous_const)
  refine effective_spoke_outer_abs_of_min hU hV hA _
    ((((hL'.mul (hl.comp continuous_fst)).mul hM).mul (hr.comp continuous_snd)).mul hR') ?_
  intro z hz
  have hD₁ : 0≤U-z.1 := sub_nonneg.mpr hz.1.2
  have hD₂ : 0≤V-z.2 := sub_nonneg.mpr hz.2.2
  have hA₁ := effective_ordered_scalar_word_abs L hL hz.1.2 hC hLc
  have hA₂ := effective_ordered_scalar_word_abs R hR hz.2.2 hC hRc
  have hSb₁ : (C*(U-z.1))^p/(p.factorial:ℝ)≤(C*U)^p/(p.factorial:ℝ) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hC hD₁)
      (mul_le_mul_of_nonneg_left (sub_le_self _ hz.1.1) hC) _) (by positivity)
  have hSb₂ : (C*(V-z.2))^q/(q.factorial:ℝ)≤(C*V)^q/(q.factorial:ℝ) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hC hD₂)
      (mul_le_mul_of_nonneg_left (sub_le_self _ hz.2.1) hC) _) (by positivity)
  simp only [abs_mul]
  calc
    _ ≤ ((C*U)^p/(p.factorial:ℝ))*C*(B*Real.exp (min z.1 z.2))*C*((C*V)^q/(q.factorial:ℝ)) := by
      gcongr
      · exact hA₁.trans hSb₁
      · exact hlc _
      · exact hMc z hz
      · exact hrc _
      · exact hA₂.trans hSb₂
    _ = _ := by unfold A; rw [pow_add,pow_add,pow_two,mul_pow,mul_pow]; ring

#print axioms effective_short_spoke_word_absolute
end
end JSP960.TrueFourCycle

