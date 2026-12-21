module

public import Response.Overlap.Debt
@[expose] public section
open Real
noncomputable section
namespace Response.Overlap
variable {x y : ℝ}

theorem exp_below {t : ℝ} (ht : t ≤ 0) : exp t ≤ 1+t+t^2/2 := by
  rw [← neg_neg t,exp_neg]
  simp only [neg_neg]
  rw [inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h := quadratic_le_exp_of_nonneg (neg_nonneg.mpr ht)
  have hp : 0 ≤ 1+t+t^2/2 := by nlinarith [sq_nonneg (1+t)]
  nlinarith [mul_le_mul_of_nonneg_right h hp,sq_nonneg (t^2)]

theorem deficit (hn : 0 ≤ x) (hy : 0 < y) (h : x ≤ y) :
    (y-x)^2 ≤ 2*y*divCost x y := by
  let t := (x-y)/y
  have he : t*y = x-y := div_mul_cancel₀ _ hy.ne'
  have hx : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hy.le
  have hh := test hn hy t
  have ht := exp_below hx
  have hd : y*t^2 ≤ 2*divCost x y := by
    nlinarith [mul_le_mul_of_nonneg_left ht hy.le,congrArg (· * t) he]
  rw [show y-x = -(t*y) by linarith,neg_sq,mul_pow]
  linarith [mul_le_mul_of_nonneg_left hd hy.le]

theorem surplus (hy : 0 < y) (h : y ≤ x) :
    (x-y)^2 ≤ 4*x*divCost x y := by
  have hx := hy.trans_le h
  let t := (x-y)/(2*x)
  have he : t*(2*x) = x-y := div_mul_cancel₀ _ (by positivity)
  have ht : 0 ≤ t := div_nonneg (by linarith) (by positivity)
  have hu : t < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hh := exp_bound_div_one_sub_of_interval ht hu
  have ha : y * (exp t - 1) ≤ x*(1-t)*t := by
    apply (mul_le_mul_of_nonneg_left (show exp t - 1 ≤ 1/(1-t)-1 by linarith) hy.le).trans
    rw [show 1/(1-t)-1 = t/(1-t) by field_simp [show 1-t ≠ 0 by linarith]; ring,← mul_div_assoc,div_le_iff₀ (by linarith)]
    have hi : y ≤ x*(1-t)^2 := by nlinarith [mul_nonneg hx.le (sq_nonneg t)]
    linarith [mul_le_mul_of_nonneg_right hi ht]
  have hd : x*t^2 ≤ divCost x y := by linarith [test hx.le hy t]
  rw [← he,mul_pow]
  linarith [mul_le_mul_of_nonneg_left hd hx.le]
end Response.Overlap
