module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

def cost (x y : ℝ) : ℝ := x * log (x/y) - x + y

/-- Pointwise Hellinger control, including zero mass. -/
theorem hellinger {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (√x - √y)^2 ≤ cost x y := by
  unfold cost
  rcases hx.eq_or_lt with eq | pos
  · subst x; simp [sq_sqrt hy.le]
  have a := sqrt_pos.mpr pos
  have b := sqrt_pos.mpr hy
  have t := log_le_sub_one_of_pos (div_pos b a)
  rw [log_div b.ne' a.ne',log_sqrt hy.le,log_sqrt pos.le] at t
  field_simp at t
  rw [log_div pos.ne' hy.ne']
  have s := mul_le_mul_of_nonneg_right t a.le
  nlinarith only [s, sq_sqrt pos.le, sq_sqrt hy.le,
    congrArg (fun z => z * (log x - log y)) (sq_sqrt pos.le)]

theorem cost_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ cost x y :=
  (sq_nonneg _).trans (hellinger hx hy)

/-- A finite, nonasymptotic replacement for the decreasing entropy ratio
in Warning II (3). T is the upper mass divided by a logarithmic factor. -/
theorem cost_bound {x y T L : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (ht : y ≤ T)
    (hL : 2 ≤ L) (gap : L ≤ log (T/y)) (cap : x ≤ L*T) :
    (x-y)^2 ≤ 4*T * cost x y := by
  have tp := hy.trans_le ht
  by_cases small : x ≤ T
  · have hs : (√x + √y)^2 ≤ 4*T := by
      nlinarith [sq_sqrt hx, sq_sqrt hy.le, sq_nonneg (√x - √y)]
    calc
      _ = (√x + √y)^2 * (√x - √y)^2 := by
        rw [← mul_pow]
        congr 1
        nlinarith [sq_sqrt hx, sq_sqrt hy.le]
      _ ≤ _ := mul_le_mul hs (hellinger hx hy) (sq_nonneg _) (by positivity)
  · have big := lt_of_not_ge small
    have hl := gap.trans (log_le_log (div_pos tp hy) (div_le_div_of_nonneg_right big.le hy.le))
    have hc : L*x ≤ 4*cost x y := by
      unfold cost
      nlinarith [mul_le_mul_of_nonneg_left hl hx]
    calc
      _ ≤ x^2 := by nlinarith
      _ ≤ L*T*x := by rw [sq]; exact mul_le_mul_of_nonneg_right cap hx
      _ = T*(L*x) := by ring
      _ ≤ T*(4*cost x y) := mul_le_mul_of_nonneg_left hc tp.le
      _ = _ := by ring
end Response.Regular
