module

public import SATMidStationary
public import SATMidJoined
@[expose] public section

/-! Common-warning and moving-price comparison using the same calibrated pair. -/

noncomputable section
namespace Response.SATSign.MidCut
open MeasureTheory Real
open Response.SAT
open Response.ER (UnitInterval)
open SATModel.Boundary (rate rate_pos regular in_box)
local notation "P" => SATModel.Boundary.prior
set_option maxHeartbeats 2200000

def multiplier (v : UnitInterval) : ℝ :=
  if √v.val ≤ 0.28 then (1/2-√v.val)/v.val else -fee (1-v.val)

private theorem mult_meas : Measurable multiplier := by
  unfold multiplier fee
  refine Measurable.ite (measurableSet_le (by fun_prop) measurable_const) ?_ ?_ <;> fun_prop

def clear (u : Input) := (u.2.val-u.1.val)*multiplier u.1

private theorem canceled {ν : ChannelLaw} (hcal : Calibrated P ν) :
    Integrable clear (law ν) ∧ (∫ u, clear u ∂law ν) = 0 := by
  let C := law ν
  let R := (pushScalar avoid_cont P P).toMeasure
  have hpair := hcal.push hcal avoid_cont avoid_affine
  have hmap : C.map Prod.fst = R := hpair.fst
  have hN : Integrable multiplier R := by
    refine ((pairInv_push regular).1.add (integrable_const 2)).mono'
      mult_meas.aestronglyMeasurable (.of_forall fun v => ?_)
    rw [Real.norm_eq_abs,Pi.add_apply]
    change |multiplier v| ≤ invValue v + 2
    unfold multiplier
    split
    · rename_i hv
      rw [abs_div,abs_of_nonneg v.property.1,div_eq_mul_inv]
      have h : |1/2-√v.val| ≤ 1 := by rw [abs_le]; constructor <;> linarith [sqrt_nonneg v.val]
      have hh := mul_le_mul_of_nonneg_right h (invValue_nonneg v)
      unfold invValue at *
      linarith only [hh]
    have h₀ : 0 ≤ 1-v.val := sub_nonneg.mpr v.property.2
    have h₁ : 1-v.val ≤ 1 := sub_le_self _ v.property.1
    have h₂ := invValue_nonneg v
    rw [abs_neg,abs_of_nonneg (show 0 ≤ fee (1-v.val) by unfold fee; positivity)]
    unfold fee
    linarith only [h₁,h₂,show (1-v.val)^3 ≤ 1 from pow_le_one₀ h₀ h₁,show (1-v.val)^10 ≤ 1 from pow_le_one₀ h₀ h₁]
  have hI : Integrable (fun u : Input => multiplier u.1) C := by
    apply (integrable_map_measure mult_meas.aestronglyMeasurable measurable_fst.aemeasurable).mp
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
      (show Measurable (fun v : UnitInterval => v.val * multiplier v) from
        measurable_subtypeVal.mul mult_meas).aestronglyMeasurable]
  unfold clear
  simp only [sub_mul]
  refine ⟨hy.sub hx, ?_⟩
  rw [integral_sub hy hx,he,sub_eq_zero]
  exact highCalibrated_weighted_projection hpair mult_meas

def priorFee (u : Input) : ℝ := (1-u.1.val)*fee (1-u.1.val)

private theorem priorFee_le {ν : ChannelLaw} (hcal : Calibrated P ν) :
    (∫ u, priorFee u ∂law ν) ≤ 0.02808 := by
  have hm (t : ℕ) : (∫ u : Input, (1-u.1.val)^t ∂law ν) = (lawMoment P t)^2 := by
    have h := actualPairMoment ν 0 t
    simp only [pow_zero, mul_one] at h
    have hh : mixed ν 0 t = lawMoment P t := by
      simpa [mixed, mono, lawMoment] using (hcal (fun x => x.val^t) (by fun_prop)).1
    rwa [hh] at h
  have h1 := (SATModel.Field.Mesh.anchors in_box 0).2
  change 10^10 * lawMoment P 1 ≤ (4291995953:ℝ) at h1
  have q1 := pow_le_pow_left₀ (mul_nonneg (by norm_num)
    (show 0 ≤ lawMoment P 1 from (SATModel.moment_mem P 1).1)) h1 2
  have h2 := (SATModel.Field.Mesh.anchors in_box 1).2
  change 10^10 * lawMoment P 2 ≤ (2672628638:ℝ) at h2
  have q2 := pow_le_pow_left₀ (mul_nonneg (by norm_num)
    (show 0 ≤ lawMoment P 2 from (SATModel.moment_mem P 2).1)) h2 2
  have h4 := (SATModel.Field.Mesh.anchors in_box 3).2
  change 10^10 * lawMoment P 4 ≤ (1483563738:ℝ) at h4
  have q4 := pow_le_pow_left₀ (mul_nonneg (by norm_num)
    (show 0 ≤ lawMoment P 4 from (SATModel.moment_mem P 4).1)) h4 2
  have h11 := (SATModel.Field.Mesh.anchors in_box 10).2
  change 10^10 * lawMoment P 11 ≤ (531225681:ℝ) at h11
  have q11 := pow_le_pow_left₀ (mul_nonneg (by norm_num)
    (show 0 ≤ lawMoment P 11 from (SATModel.moment_mem P 11).1)) h11 2
  have he (z : ℝ) : z*fee z =
      0.0915*z^1+0.0531*z^2+0.1954*z^4+1.106*z^11 := by unfold fee; ring
  simp only [priorFee,he]
  rw [integral_add (compact_int (by fun_prop)) (compact_int (by fun_prop)),
    integral_add (compact_int (by fun_prop)) (compact_int (by fun_prop)),
    integral_add (compact_int (by fun_prop)) (compact_int (by fun_prop))]
  simp only [integral_const_mul,hm]
  linarith only [q1,q2,q4,q11]

theorem response_bound (u : Input) (hu : 0 < u.1.val) :
    Frame.dust u ≤ surcharge u + priorFee u + clear u := by
  let x := √u.1.val
  let y := √u.2.val
  have hx : 0 < x := sqrt_pos.mpr hu
  have hy : 0 ≤ y := sqrt_nonneg _
  have he : x^2 = u.1.val := sq_sqrt u.1.property.1
  have he' : y^2 = u.2.val := sq_sqrt u.2.property.1
  have hv : x ≤ 1 := by nlinarith only [he.le.trans u.1.property.2]
  have hw : y ≤ 1 := by nlinarith only [he'.le.trans u.2.property.2]
  change (y-u.2.val)/x ≤ _
  unfold clear multiplier priorFee
  split
  · rename_i h
    have hr : 0.848 ≤ row (1-u.1.val) := by
      have hz : 0 ≤ 1-u.1.val := sub_nonneg.mpr u.1.property.2
      unfold row
      linarith only [hz,sq_nonneg (1-u.1.val),pow_nonneg hz 3]
    have ht := tax_nonneg (sub_nonneg.mpr u.2.property.2)
    have hs : 0 ≤ surcharge u := by
      unfold surcharge
      apply mul_nonneg (mul_nonneg u.2.property.1 (sub_nonneg.mpr u.2.property.2))
      linarith only [mul_nonneg ht (le_trans (by norm_num : (0:ℝ) ≤ 0.848) hr),hr]
    have heq : 1-x+(y^2-x^2)*((1/2-x)/x^2)-(y-y^2)/x = (y-x)^2/(2*x^2) := by
      field_simp
      ring
    have hi : 0 ≤ (y-x)^2/(2*x^2) := by positivity
    have hj := mul_nonneg (sub_nonneg.mpr hv) (start hx.le h)
    rw [← he, ← he',sqrt_sq hx.le]
    linarith only [hs,heq,hi,hj]
  rename_i h
  have hp := regular_bound (lt_of_not_ge h : 0.28 < x).le hv hy hw
  have h₀ := mul_nonneg (sub_nonneg.mpr hw) hp
  unfold surcharge
  rw [← he, ← he']
  apply (div_le_iff₀ hx).mpr
  unfold core at h₀
  linarith only [h₀]

theorem mid_price {ν : ChannelLaw} (hcal : Calibrated P ν) (hfix : ν = transform rate ν)
    (hl : 0.405 ≤ mixed ν 2 0) (hu : mixed ν 2 0 ≤ 0.411) : Frame.kappa rate ν < 0.74 := by
  have hf : Integrable priorFee (law ν) := compact_int (by unfold priorFee fee; fun_prop)
  have hs : Integrable surcharge (law ν) := compact_int surcharge_cont
  have hh := canceled hcal
  have hpos : ∀ᵐ u : Input ∂law ν, 0 < u.1.val := by
    have hmap := (hcal.push hcal avoid_cont avoid_affine).fst
    have ht : ∀ᵐ x : UnitInterval ∂(law ν).map Prod.fst, 0 < x.val := by
      rw [law,hmap]
      exact positive_avoid regular
    exact ae_of_ae_map measurable_fst.aemeasurable ht
  have hi : Integrable (fun u => surcharge u + priorFee u + clear u) (law ν) :=
    (hs.add hf).add hh.1
  have hle : ∀ᵐ u ∂law ν, Frame.dust u ≤ surcharge u + priorFee u + clear u := by
    filter_upwards [hpos] with u hx
    exact response_bound u hx
  have hd : Integrable Frame.dust (law ν) := hi.mono' Frame.dust_meas.aestronglyMeasurable (by
    filter_upwards [hle] with u h
    rw [Real.norm_of_nonneg (Frame.dust_nn u)]
    exact h)
  have h := integral_mono_ae hd hi hle
  rw [integral_add (show Integrable (fun u => surcharge u + priorFee u) (law ν) from hs.add hf)
    hh.1, hh.2, add_zero,integral_add hs hf] at h
  have hlim := h.trans (add_le_add (surcharge_le hcal hfix hl hu) (priorFee_le hcal))
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlim
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) rate_pos.le)) ?_
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left selected_warning_rate_bounds.2 (by norm_num : (0:ℝ) ≤ 2))
      (by norm_num)) (by norm_num)

end Response.SATSign.MidCut

namespace Response.SATSign
open Response.SAT
open SATModel.Boundary (rate)
local notation "P" => SATModel.Boundary.prior

theorem selected_upper_mid_price {ν : ChannelLaw} (hcal : Calibrated P ν)
    (hfix : ν = transform rate ν) (hl : 0.405 ≤ mixed ν 2 0) : Frame.kappa rate ν < 0.74 := by
  rcases le_total (mixed ν 2 0) 0.411 with hm|hm
  · exact MidCut.mid_price hcal hfix hl hm
  exact selected_kappa_mid hcal hm

theorem selected_upper_mid_sign {ν : ChannelLaw} (hcal : Calibrated P ν)
    (hfix : ν = transform rate ν) (hl : 0.405 ≤ mixed ν 2 0) : score rate ν ≤ 0 :=
  SelectedReveal.selected_mid_sign hcal hfix ((by norm_num : (0.315:ℝ) ≤ 0.405).trans hl)
    (selected_upper_mid_price hcal hfix hl).le

end Response.SATSign
