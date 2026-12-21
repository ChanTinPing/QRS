module

public import SATMidPrior
public import SATMidReveal
@[expose] public section

/-! The price cutoff at 0.411 for the stationary middle and upper ranges. -/

noncomputable section
namespace Response.SATSign
open MeasureTheory
open Response.SAT
open Response.ER (UnitInterval)
open SATModel.Boundary (rate rate_pos regular)
local notation "P" => SATModel.Boundary.prior

namespace MidDust

variable {ν : ChannelLaw}

private def multiplier (v : UnitInterval) := mark v - bill (1-v.val)

private theorem coefficient_meas : Measurable multiplier :=
  mark_meas.sub (show Continuous (fun v : UnitInterval => bill (1-v.val)) by
    unfold bill; fun_prop).measurable

private theorem cancel_bill (hcal : Calibrated P ν) :
    let C := (pushPair avoid_cont ν ν).toMeasure
    let H := fun u : Input => (u.2.val-u.1.val) * multiplier u.1
    Integrable H C ∧ (∫ u, H u ∂C) = 0 := by
  let C := (pushPair avoid_cont ν ν).toMeasure
  let R := (pushScalar avoid_cont P P).toMeasure
  have hpair := hcal.push hcal avoid_cont avoid_affine
  have hmap : C.map Prod.fst = R := hpair.fst
  have hM : Integrable mark R := by
    refine ((pairInv_push regular).1.const_mul 4).mono' mark_meas.aestronglyMeasurable ?_
    exact .of_forall fun v => by rw [Real.norm_eq_abs]; exact mark_abs v
  have hN : Integrable multiplier R := hM.sub (compact_int (by unfold bill; fun_prop))
  have hI : Integrable (fun u : Input => multiplier u.1) C := by
    apply (integrable_map_measure coefficient_meas.aestronglyMeasurable measurable_fst.aemeasurable).mp
    rwa [hmap]
  have hx : Integrable (fun u : Input => u.1.val * multiplier u.1) C :=
    hI.bdd_mul (measurable_subtypeVal.comp measurable_fst).aestronglyMeasurable
      (c := 1) (.of_forall fun u => by rw [Real.norm_eq_abs,abs_of_nonneg u.1.property.1]; exact u.1.property.2)
  have hy : Integrable (fun u : Input => u.2.val * multiplier u.1) C :=
    hI.bdd_mul (measurable_subtypeVal.comp measurable_snd).aestronglyMeasurable
      (c := 1) (.of_forall fun u => by rw [Real.norm_eq_abs,abs_of_nonneg u.2.property.1]; exact u.2.property.2)
  have he : (∫ u : Input, u.1.val * multiplier u.1 ∂C) =
      ∫ x : UnitInterval, x.val * multiplier x ∂R := by
    rw [← hmap,integral_map measurable_fst.aemeasurable
      (show Measurable (fun v : UnitInterval => v.val * multiplier v) from measurable_subtypeVal.mul coefficient_meas).aestronglyMeasurable]
  dsimp only
  simp only [sub_mul]
  refine ⟨hy.sub hx, ?_⟩
  rw [integral_sub hy hx,he,highCalibrated_weighted_projection hpair coefficient_meas,sub_self]

theorem mean_dust_bound (hcal : Calibrated P ν) :
    (∫ u : Input, Frame.dust u ∂(pushPair avoid_cont ν ν).toMeasure) ≤
      1.4*((lawMoment P 1)^2-(mixed ν 2 0)^2)+0.03638 := by
  let C := (pushPair avoid_cont ν ν).toMeasure
  let V (u : Input) := u.2.val*(1-u.2.val)
  let W (u : Input) := (1-u.1.val) * bill (1-u.1.val)
  let H (u : Input) := (u.2.val-u.1.val)*multiplier u.1
  have hv : Integrable V C := compact_int (by unfold V; fun_prop)
  have hw : Integrable W C := compact_int (by unfold W bill; fun_prop)
  have hh : Integrable H C ∧ (∫ u, H u ∂C) = 0 := cancel_bill hcal
  have hV : (∫ u, V u ∂C) = (lawMoment P 1)^2-(mixed ν 2 0)^2 := by
    have hVeq (u : Input) : V u = (1-u.2.val)-(1-u.2.val)^2 := by unfold V; ring
    have h₁ := actualPairMoment ν 1 0
    have h₂ := actualPairMoment ν 2 0
    simp only [pow_zero, one_mul, pow_one] at h₁ h₂
    simp only [hVeq]
    change (∫ u : Input, (1-u.2.val)-(1-u.2.val)^2 ∂(pushPair avoid_cont ν ν).toMeasure) = _
    rw [integral_sub (compact_int (by fun_prop)) (compact_int (by fun_prop)),
      h₁,h₂,highBlue_calibratedMean hcal]
  have hpos : ∀ᵐ u : Input ∂C, 0 < u.1.val := by
    have hmap := (hcal.push hcal avoid_cont avoid_affine).fst
    have ht : ∀ᵐ x : UnitInterval ∂C.map Prod.fst, 0 < x.val := by
      rw [hmap]
      exact positive_avoid regular
    exact ae_of_ae_map measurable_fst.aemeasurable ht
  have hi : Integrable (fun u => 1.4*V u+W u+H u) C :=
    ((hv.const_mul 1.4).add hw).add hh.1
  have hle : ∀ᵐ u ∂C, Frame.dust u ≤ 1.4*V u+W u+H u := by
    filter_upwards [hpos] with u hu
    exact dust_bound u hu
  have hd : Integrable Frame.dust C := hi.mono' Frame.dust_meas.aestronglyMeasurable (by
    filter_upwards [hle] with u hu
    rw [Real.norm_of_nonneg (Frame.dust_nn u)]
    exact hu)
  refine (integral_mono_ae hd hi hle).trans ?_
  rw [integral_add (show Integrable (fun u => 1.4 * V u + W u) C from (hv.const_mul 1.4).add hw) hh.1,hh.2,add_zero,
    integral_add (hv.const_mul 1.4) hw,integral_const_mul,hV]
  exact add_le_add_right (prior_price hcal) _

end MidDust

/-- This implication only needs calibration. -/
theorem selected_kappa_mid {ν : ChannelLaw} (hcal : Calibrated P ν)
    (hM : 0.411 ≤ mixed ν 2 0) : Frame.kappa rate ν < 0.74 := by
  have hμ₀ : 0 ≤ lawMoment P 1 := selected_warning_mean_bounds.1.trans' (by norm_num)
  have hμ := pow_le_pow_left₀ hμ₀ selected_warning_mean_bounds.2 2
  have hMsq := pow_le_pow_left₀ (show (0:ℝ) ≤ 0.411 by norm_num) hM 2
  have h := (MidDust.mean_dust_bound hcal).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (sub_le_sub hμ hMsq) (by norm_num : (0:ℝ) ≤ 1.4)) _)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) rate_pos.le)) ?_
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left selected_warning_rate_bounds.2 (by norm_num : (0:ℝ) ≤ 2))
      (by norm_num)) (by norm_num)

/-- A candidate above the blind comparison must lie below 0.411 and have
price exceeding 0.74. -/
theorem selected_mid_reduction {ν : ChannelLaw} (hcal : Calibrated P ν)
    (hfix : ν = transform rate ν) (hM : 0.315 ≤ mixed ν 2 0)
    (hs : 0 < score rate ν) :
    mixed ν 2 0 < 0.411 ∧ 0.74 < Frame.kappa rate ν := by
  have hk : 0.74 < Frame.kappa rate ν :=
    lt_of_not_ge fun h => (not_le_of_gt hs) (SelectedReveal.selected_mid_sign hcal hfix hM h)
  exact ⟨lt_of_not_ge fun h => (not_le_of_gt hk) (selected_kappa_mid hcal h).le,hk⟩

end Response.SATSign
