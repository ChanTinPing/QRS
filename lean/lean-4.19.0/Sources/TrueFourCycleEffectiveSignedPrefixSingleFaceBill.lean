module

public import TrueFourCycleEffectiveSignedPrefixSingleFace
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset
open scoped BigOperators Interval
noncomputable section

theorem effective_single_face_integrated_numerical_bill {U V A B P : ℝ}
    (hU : 0≤U) (hV : 0≤V) (hA : 0≤A) (hB : 0≤B) (hP : 0≤P) (k : ℕ) :
    let K := Icc 0 (min U V)
    (∫ s in K,B*((U-s)^k/(k.factorial:ℝ))*(A*Real.exp s*P))+
      (∫ s in K,B*((V-s)^k/(k.factorial:ℝ))*(effectiveHeadBudget 2 s U k*(A*Real.exp s))) ≤
        (A*B*(P*(U^k/(k.factorial:ℝ))+effectiveHeadBudget 2 0 U k*(V^k/(k.factorial:ℝ))))*
          (Real.exp (min U V)-1) := by
  intro K
  have hK : IsCompact K := isCompact_Icc
  let s := fun z : ℝ=>effectiveHeadBudget 2 z U k
  have hs : Continuous s := by
    unfold s effectiveHeadBudget
    exact continuous_finset_sum _ (fun i _=>
      ((continuous_const.mul (continuous_const.sub continuous_id)).pow i).div_const _)
  have hI₁ : Integrable (fun x : ℝ => B*((U-x)^k/(k.factorial:ℝ))*(A*Real.exp x*P)) (volume.restrict K) :=
    ((continuous_const.mul (((continuous_const.sub continuous_id).pow k).div_const
     (k.factorial:ℝ))).mul ((continuous_const.mul Real.continuous_exp).mul continuous_const)).continuousOn.integrableOn_compact
        (μ:=volume) hK
  have hI₂ : Integrable (fun x : ℝ => B*((V-x)^k/(k.factorial:ℝ))*(s x*(A*Real.exp x))) (volume.restrict K) :=
    ((continuous_const.mul (((continuous_const.sub continuous_id).pow k).div_const
     (k.factorial:ℝ))).mul (hs.mul (continuous_const.mul Real.continuous_exp))).continuousOn.integrableOn_compact (μ:=volume) hK
  let c := A*B*(P*(U^k/(k.factorial:ℝ))+effectiveHeadBudget 2 0 U k*(V^k/(k.factorial:ℝ)))
  have hIe : Integrable Real.exp (volume.restrict K) := Real.continuous_exp.continuousOn.integrableOn_compact hK
  have hh : (∫ z in K,B*((U-z)^k/(k.factorial:ℝ))*(A*Real.exp z*P))+
      (∫ z in K,B*((V-z)^k/(k.factorial:ℝ))*(s z*(A*Real.exp z))) ≤ ∫ z in K,c*Real.exp z := by
    rw [←integral_add hI₁ hI₂]
    apply integral_mono_ae (hI₁.add hI₂) (hIe.const_mul c)
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    have h1 : 0≤U-z := sub_nonneg.mpr (hz.2.trans (min_le_left _ _))
    have h2 : 0≤V-z := sub_nonneg.mpr (hz.2.trans (min_le_right _ _))
    have hp1 : (U-z)^k/(k.factorial:ℝ)≤U^k/(k.factorial:ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ h1 (sub_le_self _ hz.1) _) (by positivity)
    have hp2 : (V-z)^k/(k.factorial:ℝ)≤V^k/(k.factorial:ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ h2 (sub_le_self _ hz.1) _) (by positivity)
    have hp3 : s z≤effectiveHeadBudget 2 0 U k :=
      effective_head_budget_shorter (by norm_num) h1 (sub_le_self _ hz.1) k
    change B*((U-z)^k/(k.factorial:ℝ))*(A*Real.exp z*P)+B*((V-z)^k/(k.factorial:ℝ))*(s z*(A*Real.exp z))≤_
    have hA₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp1 hB) (by positivity : 0≤A*Real.exp z*P)
    have hD : s z*(A*Real.exp z)≤effectiveHeadBudget 2 0 U k*(A*Real.exp z) :=
      mul_le_mul_of_nonneg_right hp3 (by positivity)
    have hC := mul_le_mul (mul_le_mul_of_nonneg_left hp2 hB) hD
      (mul_nonneg (effective_head_budget_nonneg (by norm_num) (hz.2.trans (min_le_left _ _)) k) (by positivity))
      (by positivity : 0≤B*(V^k/(k.factorial:ℝ)))
    exact (add_le_add hA₁ hC).trans_eq (by unfold c; ring)
  refine hh.trans_eq ?_
  unfold K
  rw [integral_const_mul,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (le_min hU hV),
    integral_exp,Real.exp_zero]

#print axioms effective_single_face_integrated_numerical_bill
end
end JSP960.TrueFourCycle

