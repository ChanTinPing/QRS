module

public import ZigzagProfileRate
@[expose] public section

/-! Local inequalities at seven consecutive gaps yield a global
linear estimate for the exponential moment. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.Profile
variable {c : ℕ} {y r : ℝ}

theorem rate_line (hc : 6000 ≤ c) (hr : r ≤ rate c y) (hl : 1.75 ≤ r) (hu : r ≤ 5) :
    0.6 + 0.4*r + 0.2*law c y 0 ≤ avg c y := by
  have ha := lower_line (by omega : 7 ≤ c) y (d:=0.6+0.4*r) (by linarith)
  have hL (j : ℕ) := mul_le_mul_of_nonneg_right hl (law_pos (by omega : 1 ≤ c) y j).le
  have hU (j : ℕ) := mul_le_mul_of_nonneg_right hu (law_pos (by omega : 1 ≤ c) y j).le
  have h0 := ratio_lower hc (j:=0) (by decide) hr
  have h1 := ratio_lower hc (j:=1) (by decide) hr
  have h2 := ratio_lower hc (j:=2) (by decide) hr
  have h3 := ratio_lower hc (j:=3) (by decide) hr
  have h4 := ratio_lower hc (j:=4) (by decide) hr
  have h5 := ratio_lower hc (j:=5) (by decide) hr
  norm_num [sum_range_succ] at ha h0 h1 h2 h3 h4 h5
  linarith only [ha,h0,h1,h2,h3,h4,h5,hL 0,hL 1,hL 2,hU 3,hU 4,hU 5,hU 6,
    law_pos (by omega : 1 ≤ c) y 0]

theorem exp_moment (hc : 6000 ≤ c) (hl : 1.53 ≤ avg c y) (hu : avg c y ≤ 2.59) :
    moment c y ≤ 5*avg c y - 3 := by
  have ht := low_rate hc hl
  have hc' : 1 ≤ c := by omega
  have h : rate c y ≤ 5 := by
    by_contra! he
    linarith only [hu,rate_line hc he.le (by norm_num) le_rfl,law_pos hc' y 0]
  linarith only [rate_line hc le_rfl ht h,moment_le hc' y]

#print axioms exp_moment
end Response.Zigzag.Replica.Profile
