module

public import Response.ER.Monotone
@[expose] public section
noncomputable section
open Real
namespace Response.ER

theorem log_bounds {x : ℝ} (hx : 10000 ≤ x) :
    2/(2*x-1) < -log (1-1/x) ∧ -log (1-1/x) ≤ (2*x-1)/(2*x*(x-1)) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x-1 := by linarith
  have hx2 : 0 < 2*x-1 := by linarith
  let r := 1/(2*x-1)
  have hr : 0 < r := by unfold r; positivity
  have h1 : r < 1 := by unfold r; rw [div_lt_iff₀ hx2]; linarith
  have hs := hasSum_log_sub_log_of_abs_lt_one (show |r| < 1 from (abs_of_pos hr).trans_lt h1)
  have he : 1-1/x = (1-r)/(1+r) := by
    rw [eq_div_iff (by positivity)]
    have hu : r * (2*x-1) = 1 := div_mul_cancel₀ 1 hx2.ne'
    field_simp
    linarith
  rw [he,log_div (by linarith : 1-r ≠ 0) (by positivity),neg_sub]
  constructor
  · have h := (hasSum_nat_add_iff' 1).mpr hs
    have h' := h.summable.le_tsum 0 (fun i _ => by positivity)
    rw [h.tsum_eq] at h'
    simp at h'
    rw [show 2/(2*x-1) = 2*r by unfold r;ring]
    linarith [pow_pos hr 3]
  · have hh := (hasSum_geometric_of_lt_one (sq_nonneg r)
      (by nlinarith : r^2 < 1)).mul_left (2*r)
    apply le_trans (hasSum_le _ hs hh)
    · have e : 0 < 1-r^2 := by nlinarith
      apply le_of_eq
      rw [← div_eq_mul_inv,div_eq_div_iff e.ne' (by positivity)]
      unfold r
      field_simp
      ring
    intro i
    rw [pow_add,pow_mul,pow_one]
    calc
      _ ≤ 2 * 1 * ((r^2)^i * r) := by
        gcongr
        exact div_le_self (by norm_num) (by simp)
      _ = _ := by ring

theorem baseline {x : ℝ} (hx : 10000 ≤ x) (hl : 128 ≤ log x) :
    4/(5*x) < log x + ((2*x-1)*log x-2)/2 * log (1-1/x) ∧
    log x + ((2*x-1)*log x)/2 * log (1-1/x) < 0 := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x-1 := by linarith
  have hx2 : 0 < 2*x-1 := by linarith
  have hl' : 0 < log x := by linarith
  obtain ⟨h,h'⟩ := log_bounds hx
  have hu : 50 * log x ≤ x := by
    have hs := log_le_sub_one_of_pos (sqrt_pos.mpr hx0)
    rw [log_sqrt hx0.le] at hs
    have hs' : 100 ≤ √x := by nlinarith [sq_sqrt hx0.le, sqrt_nonneg x]
    nlinarith [sq_sqrt hx0.le]
  constructor
  · have hd : 0 < ((2*x-1)*log x-2)/2 := by nlinarith
    apply lt_of_lt_of_le _ (add_le_add_right
      (mul_le_mul_of_nonneg_left (neg_le.mp h') hd.le) (log x))
    field_simp
    linarith
  · apply lt_of_lt_of_le (add_lt_add_right
      (mul_lt_mul_of_pos_left (lt_neg.mp h) (show 0 < (2*x-1)*log x/2 by positivity)) (log x)) _
    field_simp
    linarith
end Response.ER
