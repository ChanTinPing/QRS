module

public import TrueFourCycleEffectiveMixedDuplicateIntegrable
public import TrueFourCycleEffectiveShortOccupiedScalarArm
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset MeasureTheory Set
open scoped BigOperators
noncomputable section

def effectiveMixedShortDuplicateWord {p q k : ℕ} (L : Fin p→ℝ→ℝ) (R : Fin q→ℝ→ℝ)
    (A W : Fin (k+1)→ℝ→ℝ) (U V : ℝ) : ℝ :=
  ∫ z : (Fin (k+1)→ℝ)×(Fin (k+1)→ℝ),
    effectiveArmOrderedConvolution L (z.1 0) U *
      (∏ j, A j (z.1 j)*W j (z.2 j.rev)) *
      effectiveArmOrderedConvolution R (z.2 0) V
    ∂(effectiveOrderedPhaseMeasure (k+1) U).prod (effectiveOrderedPhaseMeasure (k+1) V)

set_option maxHeartbeats 1200000 in
theorem effective_mixed_short_duplicate_word_abs {p q : ℕ} (k : ℕ)
    (L : Fin p→ℝ→ℝ) (R : Fin q→ℝ→ℝ) (A W : Fin (k+1)→ℝ→ℝ)
    (hL : ∀ i,Continuous (L i)) (hR : ∀ j,Continuous (R j))
    (hA : ∀ i,Continuous (A i)) (hW : ∀ j,Continuous (W j))
    {U V C : ℝ} (hU : 0≤U) (hV : 0≤V) (hC : 0≤C)
    (hLb : ∀ i t,|L i t|≤C) (hRb : ∀ j t,|R j t|≤C)
    (hAb : ∀ i t,|A i t|≤C) (hWb : ∀ j t,|W j t|≤C) :
    |effectiveMixedShortDuplicateWord L R A W U V|≤
      C^(p+q+2*(k+1))* (U^p/(p.factorial:ℝ))*(V^q/(q.factorial:ℝ))*
        ((U*V)^(k+1)/((k+1).factorial:ℝ)^2) := by
  let X := (Fin (k+1)→ℝ)×(Fin (k+1)→ℝ)
  let μ := (effectiveOrderedPhaseMeasure (k+1) U).prod (effectiveOrderedPhaseMeasure (k+1) V)
  let f := fun z : X=>effectiveArmOrderedConvolution L (z.1 0) U *
      (∏ j,A j (z.1 j)*W j (z.2 j.rev)) * effectiveArmOrderedConvolution R (z.2 0) V
  let B := ((C*U)^p/(p.factorial:ℝ))*(C*C)^(k+1)*((C*V)^q/(q.factorial:ℝ))
  have hz₁ : Continuous (fun z : X=>(z.1 0,U)) := ((continuous_apply 0).comp continuous_fst).prodMk continuous_const
  have hz₂ : Continuous (fun z : X=>(z.2 0,V)) := ((continuous_apply 0).comp continuous_snd).prodMk continuous_const
  have hL' : Continuous (fun z : X=>effectiveArmOrderedConvolution L (z.1 0) U) :=
    (effective_arm_convolution_joint_continuous L hL).comp hz₁
  have hR' : Continuous (fun z : X=>effectiveArmOrderedConvolution R (z.2 0) V) :=
    (effective_arm_convolution_joint_continuous R hR).comp hz₂
  have hD' : Continuous (fun z : X=>∏ j,A j (z.1 j)*W j (z.2 j.rev)) := by
    apply continuous_finset_prod _ 
    intro j _
    exact ((hA j).comp ((continuous_apply j).comp continuous_fst)).mul
      ((hW j).comp ((continuous_apply j.rev).comp continuous_snd))
  have hI := effective_duplicate_ordered_integrable_continuous (k+1) U V f ((hL'.mul hD').mul hR')
  have hAE : ∀ᵐ z : X ∂μ, |f z|≤B := by
    filter_upwards [effective_duplicate_two_order_support k U V] with z hz
    have hl := effective_ordered_scalar_word_abs L hL hz.2.1 hC hLb
    have hr := effective_ordered_scalar_word_abs R hR hz.2.2.2 hC hRb
    have hLbound : |effectiveArmOrderedConvolution L (z.1 0) U|≤(C*U)^p/(p.factorial:ℝ) :=
      hl.trans (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg hC (sub_nonneg.mpr hz.2.1))
          (mul_le_mul_of_nonneg_left (sub_le_self _ hz.1) hC) _) (by positivity))
    have hRbound : |effectiveArmOrderedConvolution R (z.2 0) V|≤(C*V)^q/(q.factorial:ℝ) :=
      hr.trans (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg hC (sub_nonneg.mpr hz.2.2.2))
          (mul_le_mul_of_nonneg_left (sub_le_self _ hz.2.2.1) hC) _) (by positivity))
    have hMbound : |∏ j,A j (z.1 j)*W j (z.2 j.rev)|≤(C*C)^(k+1) := by
      rw [abs_prod]
      have h := Finset.prod_le_prod (s:=Finset.univ) (g:=fun _ : Fin (k+1)=>C*C)
        (fun j _=>abs_nonneg (A j (z.1 j)*W j (z.2 j.rev)))
        (fun j _=>by
          rw [abs_mul]
          exact mul_le_mul (hAb j _) (hWb j _) (abs_nonneg _) hC)
      simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using h
    unfold f B
    simp only [abs_mul]
    exact mul_le_mul (mul_le_mul hLbound hMbound (abs_nonneg _) (by positivity)) hRbound
      (abs_nonneg _) (by positivity)
  change |∫ z,f z ∂μ| ≤ _
  refine (abs_integral_le_integral_abs).trans ?_
  have h := integral_mono_ae hI.abs (integrable_const B) hAE
  rw [integral_const,show μ.real Set.univ = (U^(k+1)/((k+1).factorial:ℝ))*(V^(k+1)/((k+1).factorial:ℝ)) from
    effective_ordered_phase_product_mass (k+1) hU hV,smul_eq_mul] at h
  refine h.trans_eq ?_
  unfold B
  simp only [mul_pow,pow_add,pow_mul]
  ring

#print axioms effective_mixed_short_duplicate_word_abs
end
end JSP960.TrueFourCycle

