module

public import Response.Regular.Transfer
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

/-- Transfer via square roots. The log cap uses the planted mass y,
so no lower bound on the intermediate mass w is necessary. -/
theorem root_transfer {x w y L : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) (hy : 0 < y)
    (hl : 1 ≤ L) (cap : log (x/y) ≤ L) :
    cost x y ≤ 260*cost w y + 260*L*(√x-√w)^2 := by
  have hn := cost_nonneg hw hy
  have he : 0 ≤ L*(√x-√w)^2 := mul_nonneg (by linarith) (sq_nonneg _)
  by_cases s : x ≤ 64*y
  · have b : cost x y ≤ 130*(√x-√y)^2 := by
      have p : (√x+√y)^2 ≤ 130*y := by
        nlinarith [sq_sqrt hx,sq_sqrt hy.le,sq_nonneg (√x-√y)]
      apply le_of_mul_le_mul_right _ hy
      refine (upper_cost hx hy).trans ?_
      calc
        _ = (√x-√y)^2 * (√x+√y)^2 := by
          rw [← mul_pow]; congr 1; nlinarith [sq_sqrt hx,sq_sqrt hy.le]
        _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left p (sq_nonneg (√x-√y))]
    linarith only [b,hellinger hw hy,sq_nonneg (√x+√y-2*√w),
      mul_le_mul_of_nonneg_right hl (sq_nonneg (√x-√w))]
  have large : 0 < x := by linarith
  have cs : cost x y ≤ x*log (x/y) := by unfold cost; linarith
  by_cases m : x ≤ 4*w
  · have big := log_large hy (show 16*y ≤ w by linarith)
    have wp : 0 < w := by linarith
    have p := log_le_log (div_pos large hy)
      (show x/y ≤ 4*(w/y) by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right m hy.le)
    rw [log_mul (by norm_num) (by positivity)] at p
    have b : log (x/y) ≤ 3+log (w/y) := by
      linarith [log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]
    have c : w*log (w/y) ≤ 2*cost w y := by
      unfold cost; nlinarith [mul_le_mul_of_nonneg_left big hw]
    linarith only [cs,c,he,hn,mul_le_mul_of_nonneg_left big hw,
      mul_le_mul m b (by linarith [log_large hy (show 16*y ≤ x by linarith)]) (by positivity)]
  have b : 2*√w ≤ √x := by
    nlinarith [sq_sqrt hw,sq_sqrt hx,sqrt_nonneg x]
  have p : x ≤ 4*(√x-√w)^2 := by
    nlinarith [sq_sqrt hx,mul_self_le_mul_self (sqrt_nonneg x)
      (show √x ≤ 2*(√x-√w) by linarith)]
  linarith only [cs,he,hn,mul_le_mul_of_nonneg_left cap hx,
    mul_le_mul_of_nonneg_right p (show 0 ≤ L by linarith)]

end Response.Regular
