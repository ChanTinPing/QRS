module

public import TrueFourCycleEffectiveSignedPrefixSpokeNumerics
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset
open scoped BigOperators
noncomputable section

theorem effective_head_budget_shorter {C a b U : ℝ}
    (hC : 0≤C) (h : 0≤b-a) (hU : b-a≤U) (k : ℕ) :
    effectiveHeadBudget C a b k≤effectiveHeadBudget C 0 U k := by
  unfold effectiveHeadBudget
  simp only [sub_zero]
  apply Finset.sum_le_sum
  intro l _
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (mul_nonneg hC h) (mul_le_mul_of_nonneg_left hU hC)

theorem effective_spoke_integrated_numerical_bill {U V B P : ℝ}
    (hU : 0≤U) (hV : 0≤V) (hB : 0≤B) (hP : 0≤P) (k : ℕ) :
    let K := Icc 0 U ×ˢ Icc 0 V
    let d := fun z : ℝ×ℝ=>32*Real.exp (min z.1 z.2)
    (∫ z in K,B*((U-z.1)^k/(k.factorial:ℝ))*(d z*P))+
      (∫ z in K,B*((V-z.2)^k/(k.factorial:ℝ))*(effectiveHeadBudget 2 z.1 U k*d z)) ≤
        (32*B*(P*(U^k/(k.factorial:ℝ))+effectiveHeadBudget 2 0 U k*(V^k/(k.factorial:ℝ))))*
          min (V*(Real.exp U-1)) (U*(Real.exp V-1)) := by
  intro K d
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hd : Continuous d := continuous_const.mul
    (Real.continuous_exp.comp (continuous_fst.min continuous_snd))
  let s := fun z : ℝ×ℝ=>effectiveHeadBudget 2 z.1 U k
  have hs : Continuous s := by
    unfold s effectiveHeadBudget
    exact continuous_finset_sum _ (fun i _=>
      ((continuous_const.mul (continuous_const.sub continuous_fst)).pow i).div_const _)
  have hI₁ : Integrable (fun z : ℝ×ℝ => B*((U-z.1)^k/(k.factorial:ℝ))*(d z*P)) (volume.restrict K) := ((continuous_const.mul (((continuous_const.sub continuous_fst).pow k).div_const
     (k.factorial:ℝ))).mul (hd.mul (show Continuous (fun _ : ℝ×ℝ=>P) from continuous_const))).continuousOn.integrableOn_compact
        (μ:=volume) hK
  have hI₂ : Integrable (fun z : ℝ×ℝ => B*((V-z.2)^k/(k.factorial:ℝ))*(s z*d z)) (volume.restrict K) := ((continuous_const.mul (((continuous_const.sub continuous_snd).pow k).div_const
     (k.factorial:ℝ))).mul (hs.mul hd)).continuousOn.integrableOn_compact (μ:=volume) hK
  let c := 32*B*(P*(U^k/(k.factorial:ℝ))+effectiveHeadBudget 2 0 U k*(V^k/(k.factorial:ℝ)))
  have hc₁ : 0≤effectiveHeadBudget 2 0 U k := effective_head_budget_nonneg (by norm_num) hU k
  have hc : 0≤c := by unfold c; positivity
  have hIe : Integrable (fun z : ℝ×ℝ=>Real.exp (min z.1 z.2)) (volume.restrict K) :=
    (Real.continuous_exp.comp (continuous_fst.min continuous_snd)).continuousOn.integrableOn_compact hK
  have hPos (z : ℝ×ℝ) : 0≤d z := by unfold d; positivity
  have hh : (∫ z in K,B*((U-z.1)^k/(k.factorial:ℝ))*(d z*P))+
      (∫ z in K,B*((V-z.2)^k/(k.factorial:ℝ))*(s z*d z)) ≤
      ∫ z in K,c*Real.exp (min z.1 z.2) := by
    rw [←integral_add hI₁ hI₂]
    apply integral_mono_ae (hI₁.add hI₂) (hIe.const_mul c)
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    have h1 : 0≤U-z.1 := sub_nonneg.mpr hz.1.2
    have h2 : 0≤V-z.2 := sub_nonneg.mpr hz.2.2
    have hp1 : (U-z.1)^k/(k.factorial:ℝ)≤U^k/(k.factorial:ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ h1 (sub_le_self _ hz.1.1) _) (by positivity)
    have hp2 : (V-z.2)^k/(k.factorial:ℝ)≤V^k/(k.factorial:ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ h2 (sub_le_self _ hz.2.1) _) (by positivity)
    have hp3 : s z≤effectiveHeadBudget 2 0 U k :=
      effective_head_budget_shorter (by norm_num) h1 (sub_le_self _ hz.1.1) k
    change B*((U-z.1)^k/(k.factorial:ℝ))*(d z*P)+B*((V-z.2)^k/(k.factorial:ℝ))*(s z*d z)≤_
    have hA := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp1 hB) (mul_nonneg (hPos z) hP)
    have hD : s z*d z≤effectiveHeadBudget 2 0 U k*d z := mul_le_mul_of_nonneg_right hp3 (hPos z)
    have hC := mul_le_mul (mul_le_mul_of_nonneg_left hp2 hB) hD
      (mul_nonneg (effective_head_budget_nonneg (by norm_num) hz.1.2 k) (hPos z))
      (by positivity : 0≤B*(V^k/(k.factorial:ℝ)))
    exact (add_le_add hA hC).trans_eq (by unfold d c; ring)
  refine hh.trans ?_
  rw [MeasureTheory.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (effective_spoke_integral_exp_min hU hV) hc

#print axioms effective_spoke_integrated_numerical_bill
end
end JSP960.TrueFourCycle

