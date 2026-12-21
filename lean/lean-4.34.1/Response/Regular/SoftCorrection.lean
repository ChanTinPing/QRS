module

public import Response.Regular.CapCorrection
public import Response.Regular.CappedTable
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

theorem soft_correction {x y A B ε t : ℝ}
    (c : CapReady x y A B) (he : 0 ≤ ε) (small : y ≤ ε*B)
    (ht : 0 ≤ t) (hb : t ≤ 1/2) (h : Bool) :
    |cappedGauge t x y A B false h - y| ≤ 3*√y*|√x-√y| + 2*ε*(√x-√y)^2 := by
  have hx := c.input
  have hy := c.reference
  cases h with
  | false =>
    refine (capped_correction c he small).trans ?_
    gcongr
    linarith [sqrt_nonneg y]
  | true =>
    let m := cappedGauge t x y A B false true
    have hm : 0 ≤ m := (cappedGauge_bounds ht hb c false true).1
    have g : m ≤ 4*y := by
      change y * tilt t x y ≤ 4*y
      linarith only [mul_le_mul_of_nonneg_left
        ((tilt_range ht hx hy).2.trans (show 1+t ≤ 4 by linarith)) hy]
    have z : √m ≤ 2*√y := by
      nlinarith [sqrt_nonneg y,sq_sqrt hm,sq_sqrt hy]
    have a : |√m-√y| ≤ |√x-√y| :=
      sq_le_sq.mp (cappedGauge_distance ht hb c false true)
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity : 0 ≤ 2*ε*(√x-√y)^2))
    change |m-y| ≤ _
    rw [show m-y = (√m+√y)*(√m-√y) by nlinarith [sq_sqrt hm,sq_sqrt hy],
      abs_mul,abs_of_nonneg (by positivity : 0 ≤ √m+√y)]
    exact mul_le_mul (by linarith) a (abs_nonneg _) (by positivity)

theorem scaled_soft_correction {r x y A B ε t : ℝ} (hr : 0 < r)
    (c : CapReady x (r*y) A B) (he : 0 ≤ ε) (small : r*y ≤ ε*B)
    (ht : 0 ≤ t) (hb : t ≤ 1/2) (h : Bool) :
    |cappedGauge t x (r*y) A B false h / r - y| ≤
      3*√y*|√(x/r)-√y| + 2*ε*(√(x/r)-√y)^2 := by
  have g := soft_correction c he small ht hb h
  have e : √x - √(r*y) = √r * (√(x/r)-√y) := by
    rw [mul_sub,← sqrt_mul hr.le,mul_div_cancel₀ _ hr.ne',sqrt_mul hr.le]
  rw [e,abs_mul,abs_of_nonneg (sqrt_nonneg r),sqrt_mul hr.le,mul_pow,sq_sqrt hr.le] at g
  rw [← mul_le_mul_iff_right₀ hr,← abs_of_pos hr,← abs_mul,abs_of_pos hr,
    mul_sub,mul_div_cancel₀ _ hr.ne']
  refine g.trans_eq ?_
  ring_nf
  rw [sq_sqrt hr.le]
  ring

end Response.Regular
