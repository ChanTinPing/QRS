module

public import Response.SAT.Affine
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT
open Observation

theorem costs {x y z u : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hx : u ≤ x) (hy : u ≤ y) (hx' : x < 1) (hy' : y < 1) :
    |raw z u| ≤ 1 + (1-x)⁻¹ * (1-y)⁻¹ ∧ |adjusted z u| ≤ (1-x)⁻¹ := by
  have hu := hx.trans_lt hx'
  have h1 := sub_pos.mpr hu
  have h2 := sub_pos.mpr hx'
  have h3 := sub_pos.mpr hy'
  have h4 := sub_nonneg.mpr hz.2
  have h5 := sub_le_self 1 hz.1
  have ha : (1-u)⁻¹ ≤ (1-x)⁻¹ := by
    simpa using one_div_le_one_div_of_le h2 (sub_le_sub_left hx 1)
  have hb : (1-u)⁻¹ ≤ (1-y)⁻¹ := by
    simpa using one_div_le_one_div_of_le h3 (sub_le_sub_left hy 1)
  let w := (1-z)/(1-u)
  have hw : 0 ≤ w := div_nonneg h4 h1.le
  have hd : w ≤ (1-u)⁻¹ := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right h5 h1.le
  constructor
  · change |w * log w| ≤ _
    rw [abs_le]
    constructor
    · linarith [self_sub_one_le_mul_log hw,
        show 0 ≤ (1-x)⁻¹ * (1-y)⁻¹ by positivity]
    rcases hw.eq_or_lt with h|h
    · rw [← h,zero_mul]; positivity
    exact (mul_le_mul_of_nonneg_left ((log_le_sub_one_of_pos h).trans
      (sub_le_self _ zero_le_one)) hw).trans
      ((mul_le_mul (hd.trans ha) (hd.trans hb) hw (by positivity)).trans
        (le_add_of_nonneg_left zero_le_one))
  unfold adjusted logCost
  rw [abs_of_nonneg (div_nonneg (by linarith [self_sub_one_le_mul_log h4]) h1.le)]
  apply le_trans _ ha
  rw [← one_div]
  exact div_le_div_of_nonneg_right (by linarith [mul_log_nonpos h4 h5,hz.2]) h1.le
end Response.SAT
