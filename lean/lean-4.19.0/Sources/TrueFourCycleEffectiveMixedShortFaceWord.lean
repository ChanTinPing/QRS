module

public import TrueFourCycleEffectiveMixedPositiveOccupiedFace
public import TrueFourCycleEffectiveShortOccupiedScalarArm
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory
open scoped BigOperators Interval
noncomputable section

def effectiveMixedShortFaceWord {p q : ℕ} (L : Fin p→ℝ→ℝ) (R : Fin q→ℝ→ℝ)
    (H : ℝ→ℝ) (U V : ℝ) : ℝ :=
  ∫ s in Icc 0 (min U V),effectiveArmOrderedConvolution L s U*
    (Real.exp s*H s)*effectiveArmOrderedConvolution R s V

set_option maxHeartbeats 1400000 in
theorem effective_mixed_short_face_word_abs {p q : ℕ}
    (L : Fin p→ℝ→ℝ) (R : Fin q→ℝ→ℝ) (H : ℝ→ℝ)
    (hL : ∀ i,Continuous (L i)) (hR : ∀ j,Continuous (R j)) (hH : Continuous H)
    {U V C : ℝ} (hU : 0≤U) (hV : 0≤V) (hC : 0≤C)
    (hLb : ∀ i t,|L i t|≤C) (hRb : ∀ j t,|R j t|≤C) (hHb : ∀ t,|H t|≤C) :
    |effectiveMixedShortFaceWord L R H U V|≤
      C^(p+q+1)*(U^p/(p.factorial:ℝ))*(V^q/(q.factorial:ℝ))*Real.exp (min U V) := by
  let K := Icc 0 (min U V)
  let f := fun s=>effectiveArmOrderedConvolution L s U*
    (Real.exp s*H s)*effectiveArmOrderedConvolution R s V
  let B := ((C*U)^p/(p.factorial:ℝ))*C*((C*V)^q/(q.factorial:ℝ))
  have hK : IsCompact K := isCompact_Icc
  have hz₁ : Continuous (fun s : ℝ=>(s,U)) := continuous_id.prodMk continuous_const
  have hz₂ : Continuous (fun s : ℝ=>(s,V)) := continuous_id.prodMk continuous_const
  have hf : Continuous f :=
    (((effective_arm_convolution_joint_continuous L hL).comp hz₁).mul
      (Real.continuous_exp.mul hH)).mul ((effective_arm_convolution_joint_continuous R hR).comp hz₂)
  have hI : Integrable f (volume.restrict K) := hf.continuousOn.integrableOn_compact hK
  have hE : Integrable (fun s=>Real.exp s) (volume.restrict K) :=
    Real.continuous_exp.continuousOn.integrableOn_compact hK
  have hAe : ∀ᵐ s ∂volume.restrict K,|f s|≤B*Real.exp s := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with s hs
    have hSU := hs.2.trans (min_le_left U V)
    have hSV := hs.2.trans (min_le_right U V)
    have h₁ : |effectiveArmOrderedConvolution L s U|≤(C*U)^p/(p.factorial:ℝ) :=
      (effective_ordered_scalar_word_abs L hL hSU hC hLb).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hC (sub_nonneg.mpr hSU))
          (mul_le_mul_of_nonneg_left (sub_le_self _ hs.1) hC) _) (by positivity))
    have h₂ : |effectiveArmOrderedConvolution R s V|≤(C*V)^q/(q.factorial:ℝ) :=
      (effective_ordered_scalar_word_abs R hR hSV hC hRb).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hC (sub_nonneg.mpr hSV))
          (mul_le_mul_of_nonneg_left (sub_le_self _ hs.1) hC) _) (by positivity))
    have hH' : |Real.exp s*H s|≤Real.exp s*C := by
      rw [abs_mul,abs_of_pos (Real.exp_pos s)]
      exact mul_le_mul_of_nonneg_left (hHb s) (Real.exp_pos _).le
    unfold f B
    rw [abs_mul,abs_mul]
    refine (mul_le_mul (mul_le_mul h₁ hH' (abs_nonneg _) (by positivity)) h₂ (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  change |∫ s,f s ∂volume.restrict K|≤_
  refine (abs_integral_le_integral_abs).trans ?_
  have H₁ := integral_mono_ae hI.abs (hE.const_mul B) hAe
  rw [MeasureTheory.integral_const_mul] at H₁
  have hE' : (∫ s,Real.exp s ∂volume.restrict K)≤Real.exp (min U V) := by
    unfold K
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (le_min hU hV),
      integral_exp,Real.exp_zero]
    linarith
  refine H₁.trans ((mul_le_mul_of_nonneg_left hE' (by unfold B; positivity)).trans_eq ?_)
  unfold B
  simp only [mul_pow,pow_add,pow_one]
  ring

#print axioms effective_mixed_short_face_word_abs
end
end JSP960.TrueFourCycle

