module

public import SATMidDust
@[expose] public section

/-! The selected prior pays the conditional polynomial using nine of its
first twelve moments. -/

noncomputable section
namespace Response.SATSign.MidDust
open MeasureTheory
open Response.SAT
open SATModel.Boundary (rate in_box)
local notation "P" => SATModel.Boundary.prior
set_option maxHeartbeats 2000000

private def weighted (f : ℕ → ℝ) :=
  (113011 * f 1 + 96327 * f 2 + 50043 * f 3 + 393548 * f 4 - 1129810 * f 5 + 1829677 * f 6 -
    4008991 * f 9 + 10085657 * f 11 - 6429423 * f 12)/1000000

theorem scalar_price : weighted (fun t => (lawMoment P t)^2) ≤ 0.03638 := by
  have h1 := (SATModel.Field.Mesh.anchors in_box 0).2
  change 10^10 * lawMoment P 1 ≤ (4291995953:ℝ) at h1
  have q1 := pow_le_pow_left₀ (mul_nonneg (by norm_num) (show 0 ≤ lawMoment P 1 from (SATModel.moment_mem P 1).1)) h1 2
  have h2 := (SATModel.Field.Mesh.anchors in_box 1).2
  change 10^10 * lawMoment P 2 ≤ (2672628638:ℝ) at h2
  have q2 := pow_le_pow_left₀ (mul_nonneg (by norm_num) (show 0 ≤ lawMoment P 2 from (SATModel.moment_mem P 2).1)) h2 2
  have h3 := (SATModel.Field.Mesh.anchors in_box 2).2
  change 10^10 * lawMoment P 3 ≤ (1918231269:ℝ) at h3
  have q3 := pow_le_pow_left₀ (mul_nonneg (by norm_num) (show 0 ≤ lawMoment P 3 from (SATModel.moment_mem P 3).1)) h3 2
  have h4 := (SATModel.Field.Mesh.anchors in_box 3).2
  change 10^10 * lawMoment P 4 ≤ (1483563738:ℝ) at h4
  have q4 := pow_le_pow_left₀ (mul_nonneg (by norm_num) (show 0 ≤ lawMoment P 4 from (SATModel.moment_mem P 4).1)) h4 2
  have h5 := (SATModel.Field.Mesh.anchors in_box 4).1
  change (1201681240:ℝ) ≤ 10^10 * lawMoment P 5 at h5
  have q5 := pow_le_pow_left₀ (by norm_num) h5 2
  have h6 := (SATModel.Field.Mesh.anchors in_box 5).2
  change 10^10 * lawMoment P 6 ≤ (1004619648:ℝ) at h6
  have q6 := pow_le_pow_left₀ (mul_nonneg (by norm_num) (show 0 ≤ lawMoment P 6 from (SATModel.moment_mem P 6).1)) h6 2
  have h9 := (SATModel.Field.Mesh.anchors in_box 8).1
  change (660425575:ℝ) ≤ 10^10 * lawMoment P 9 at h9
  have q9 := pow_le_pow_left₀ (by norm_num) h9 2
  have h11 := (SATModel.Field.Mesh.anchors in_box 10).2
  change 10^10 * lawMoment P 11 ≤ (531225681:ℝ) at h11
  have q11 := pow_le_pow_left₀ (mul_nonneg (by norm_num) (show 0 ≤ lawMoment P 11 from (SATModel.moment_mem P 11).1)) h11 2
  have h12 := (SATModel.Field.Mesh.anchors in_box 11).1
  change (482393103:ℝ) ≤ 10^10 * lawMoment P 12 at h12
  have q12 := pow_le_pow_left₀ (by norm_num) h12 2
  simp only [weighted]
  linarith only [q1,q2,q3,q4,q5,q6,q9,q11,q12]

theorem prior_price {ν : ChannelLaw} (hcal : Calibrated P ν) :
    (∫ u : Input, (1-u.1.val) * bill (1-u.1.val) ∂(pushPair avoid_cont ν ν).toMeasure)
    ≤ 0.03638 := by
  let C := (pushPair avoid_cont ν ν).toMeasure
  have hm (t : ℕ) : (∫ u : Input, (1-u.1.val)^t ∂C) = (lawMoment P t)^2 := by
    have h := actualPairMoment ν 0 t
    simp only [pow_zero, mul_one] at h
    have hh : mixed ν 0 t = lawMoment P t := by
      simpa [mixed, mono, lawMoment] using (hcal (fun x => x.val^t) (by fun_prop)).1
    rwa [hh] at h
  have he (z : ℝ) : z*bill z = weighted (fun t => z^t) := by unfold bill weighted; ring
  change (∫ u : Input, (1-u.1.val) * bill (1-u.1.val) ∂C) ≤ 0.03638
  simp_rw [he]
  refine le_trans ?_ scalar_price
  unfold weighted
  rw [integral_div]
  repeat' first | rw [integral_add (compact_int (by fun_prop)) (compact_int (by fun_prop))]
                | rw [integral_sub (compact_int (by fun_prop)) (compact_int (by fun_prop))]
  simp only [integral_const_mul,hm,le_refl]

end Response.SATSign.MidDust
