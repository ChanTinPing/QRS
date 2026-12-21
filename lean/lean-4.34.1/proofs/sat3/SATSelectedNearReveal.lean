module

public import SATSelectedReveal
public import SATSelectedHighEnvelope
@[expose] public section

/-! The selected low-price sign comparison covers an entire interval near full revelation. -/

noncomputable section
namespace Response.SATSign
open MeasureTheory
open Response.SAT
open SATModel.Boundary (rate rate_pos regular in_box)
local notation "P" => SATModel.Boundary.prior
local notation "center" => (0.265 : ℝ)

private def varianceTerm (u : Input) : ℝ := u.2.val * (1-u.2.val)

private def oddsTerm (u : Input) : ℝ := (1-u.2.val) * invValue u.1

private def tangentTerm (u : Input) : ℝ :=
  (varianceTerm u+center^3*(1-u.2.val))/(1+center)^3

private theorem dust_le_young (u : Input) :
    Frame.dust u ≤ (7*tangentTerm u+oddsTerm u/7)/2 := by
  let w := u.2.val
  let y := Real.sqrt w
  let s := Real.sqrt u.1.val
  have hw : w ≤ 1 := u.2.property.2
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hysq : y^2 = w := Real.sq_sqrt u.2.property.1
  have hssq : (s⁻¹)^2 = invValue u.1 := by
    rw [inv_pow, Real.sq_sqrt u.1.property.1]
    rfl
  let f := y/(1+y)
  have hy' : 0 < 1+y := by linarith only [hy]
  have h₁ : y-w = f*(1-w) := by
    unfold f
    field_simp [hy'.ne']
    nlinarith only [hysq]
  have ht : f^2 ≤ (w+center^3)/(1+center)^3 := by
    unfold f
    rw [div_pow]
    apply (div_le_div_iff₀ (sq_pos_of_pos hy') (by norm_num)).2
    rw [← hysq, ← sub_nonneg]
    rw [show (y^2+center^3)*(1+y)^2-y^2*(1+center)^3 =
      (y-center)^2*(y^2+(2+2*center)*y+center) by ring]
    positivity
  have h₂ : 2*f*s⁻¹ ≤ 7*f^2+(s⁻¹)^2/7 := by
    nlinarith only [sq_nonneg (7*f-s⁻¹)]
  have h₃ := mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hw)
  have h₄ := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hw)
  rw [hssq] at h₃
  have he : (w+center^3)/(1+center)^3*(1-w) = tangentTerm u := by
    unfold tangentTerm varianceTerm w
    ring
  calc
    Frame.dust u = (y-w)*s⁻¹ := by rfl
    _ = f*(1-w)*s⁻¹ := by rw [h₁]
    _ ≤ _ := by
      unfold oddsTerm
      change f*(1-w)*s⁻¹ ≤ (7*tangentTerm u+((1-w)*invValue u.1)/7)/2
      linarith only [h₃, h₄, he]

/-- A bound on the actual price in terms of the second moment and the selected
scalar warning odds. This uses the calibrated pair and the pointwise Young bound. -/
theorem selected_kappa_tangent {ν : ChannelLaw} (hcal : Calibrated P ν) :
    Frame.kappa rate ν ≤ rate * (7*(((1+center^3)*(lawMoment P 1)^2-(mixed ν 2 0)^2)/
      (1+center)^3)+(pairInv P-1)/7) := by
  let C := (pushPair avoid_cont ν ν).toMeasure
  let R := (pushScalar avoid_cont P P).toMeasure
  have hpair := hcal.push hcal avoid_cont avoid_affine
  have hInv := pairInv_push regular
  have hMap : C.map Prod.fst = R := hpair.fst
  have hI₁ : Integrable (fun u : Input => invValue u.1) C := by
    apply (integrable_map_measure invValue_meas.aestronglyMeasurable measurable_fst.aemeasurable).mp
    rw [hMap]
    exact hInv.1
  have hI₂ : Integrable (fun u : Input => u.2.val * invValue u.1) C :=
    hI₁.bdd_mul (measurable_subtypeVal.comp measurable_snd).aestronglyMeasurable
      (c := 1) (.of_forall fun u => by rw [Real.norm_eq_abs, abs_of_nonneg u.2.property.1]; exact u.2.property.2)
  have hOdds : ∀ u : Input, oddsTerm u = invValue u.1-u.2.val*invValue u.1 := by
    intro u
    unfold oddsTerm
    ring
  have hB : Integrable oddsTerm C := by
    rw [funext hOdds]
    exact hI₁.sub hI₂
  have hR : (∫ x, x.val * invValue x ∂R) = 1 := by
    have hpos : ∀ᵐ x ∂R, 0 < x.val := positive_avoid regular
    calc
      _ = ∫ _ : Response.ER.UnitInterval, (1:ℝ) ∂R := by
        apply integral_congr_ae
        filter_upwards [hpos] with x hx
        exact mul_inv_cancel₀ hx.ne'
      _ = 1 := by simp [R]
  have hBI : (∫ u, oddsTerm u ∂C) = pairInv P-1 := by
    simp only [hOdds]
    rw [integral_sub hI₁ hI₂, highCalibrated_weighted_projection hpair invValue_meas]
    change (∫ u : Input, invValue u.1 ∂C) - (∫ x, x.val * invValue x ∂R) = _
    rw [hR, ← integral_map measurable_fst.aemeasurable invValue_meas.aestronglyMeasurable, hMap]
    exact congrArg (·-1) hInv.2
  have hA : Integrable varianceTerm C := compact_int (by unfold varianceTerm; fun_prop)
  have hAI : (∫ u, varianceTerm u ∂C) = (lawMoment P 1)^2-(mixed ν 2 0)^2 := by
    have hAeq (u : Input) : varianceTerm u = (1-u.2.val)-(1-u.2.val)^2 := by
      unfold varianceTerm
      ring
    have hA₁ : Integrable (fun u : Input => 1-u.2.val) C := compact_int (by fun_prop)
    have hA₂ : Integrable (fun u : Input => (1-u.2.val)^2) C := compact_int (by fun_prop)
    have h₁ := actualPairMoment ν 1 0
    have h₂ := actualPairMoment ν 2 0
    simp only [pow_zero, one_mul, pow_one] at h₁ h₂
    simp only [hAeq]
    change (∫ u : Input, (1-u.2.val)-(1-u.2.val)^2 ∂(pushPair avoid_cont ν ν).toMeasure) = _
    rw [integral_sub hA₁ hA₂, h₁, h₂, highBlue_calibratedMean hcal]
  have hZ : Integrable (fun u : Input => 1-u.2.val) C := compact_int (by fun_prop)
  have hZI : (∫ u : Input, 1-u.2.val ∂C) = (lawMoment P 1)^2 := by
    have h := actualPairMoment ν 1 0
    simp only [pow_zero, one_mul, pow_one, highBlue_calibratedMean hcal] at h
    exact h
  have hT : Integrable tangentTerm C := (hA.add (hZ.const_mul _)).div_const _
  have hTI : (∫ u, tangentTerm u ∂C) =
      ((1+center^3)*(lawMoment P 1)^2-(mixed ν 2 0)^2)/(1+center)^3 := by
    unfold tangentTerm
    rw [integral_div, integral_add hA (hZ.const_mul _), integral_const_mul, hAI, hZI]
    ring
  have hQ : Integrable (fun u => (7*tangentTerm u+oddsTerm u/7)/2) C :=
    ((hT.const_mul 7).add (hB.div_const 7)).div_const 2
  have hD : Integrable Frame.dust C := hQ.mono' Frame.dust_meas.aestronglyMeasurable
    (.of_forall fun u => by rw [Real.norm_of_nonneg (Frame.dust_nn u)]; exact dust_le_young u)
  have hDq := integral_mono hD hQ dust_le_young
  rw [integral_div, integral_add (hT.const_mul 7) (hB.div_const 7), integral_const_mul,
    integral_div, hTI, hBI] at hDq
  have hmul := mul_le_mul_of_nonneg_left hDq (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) rate_pos.le)
  change 2*rate*(∫ u, Frame.dust u ∂C) ≤ _
  linarith only [hmul]

/-- All calibrated channels in the near-revelation interval satisfy the
verified low-price test, whether stationary or not. -/
theorem selected_kappa_near_reveal {ν : ChannelLaw} (hcal : Calibrated P ν)
    (hM : 0.4137 ≤ mixed ν 2 0) : Frame.kappa rate ν ≤ 0.74 := by
  have hOdds : pairInv P-1 ≤ 0.41 := by
    have h := pairOdds_le_selected in_box.2 in_box.1
    rw [(pairOdds_int regular).2] at h
    rwa [show (0.41:ℝ) = 41/100 by norm_num]
  have hμ₀ : 0 ≤ lawMoment P 1 := selected_warning_mean_bounds.1.trans' (by norm_num)
  have hμ := pow_le_pow_left₀ hμ₀ selected_warning_mean_bounds.2 2
  have hMsq := pow_le_pow_left₀ (show (0:ℝ) ≤ 0.4137 by norm_num) hM 2
  refine (selected_kappa_tangent hcal).trans ?_
  have hμ' := mul_le_mul_of_nonneg_left hμ (show 0 ≤ 1+center^3 by norm_num)
  have hU : 7*(((1+center^3)*(lawMoment P 1)^2-(mixed ν 2 0)^2)/(1+center)^3)+(pairInv P-1)/7 ≤
      (7*(((1+center^3)*(0.4292 : ℝ)^2-(0.4137 : ℝ)^2)/(1+center)^3)+0.41/7) := by
    exact add_le_add (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (sub_le_sub hμ' hMsq) (by norm_num)) (by norm_num))
      (div_le_div_of_nonneg_right hOdds (by norm_num))
  refine (mul_le_mul_of_nonneg_left hU rate_pos.le).trans ?_
  exact (mul_le_mul_of_nonneg_right selected_warning_rate_bounds.2 (by norm_num)).trans (by norm_num)

/-- The near-revelation stationary sign has only the second-moment restriction. -/
theorem selected_near_reveal_sign {ν : ChannelLaw} (hcal : Calibrated P ν)
    (hfix : ν = transform rate ν) (hM : 0.4137 ≤ mixed ν 2 0) : score rate ν ≤ 0 :=
  SelectedReveal.selected_reveal_sign hcal hfix ((by norm_num : (0.368 : ℝ) ≤ 0.4137).trans hM)
    (selected_kappa_near_reveal hcal hM)

end Response.SATSign
