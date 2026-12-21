module

public import ZigzagProfileMoment
@[expose] public section

/-! A finite certificate for two lower bounds on the tilt parameter.
The exponential moment controls the remainder beyond gap four. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.Profile
variable {c : ℕ} {y : ℝ}

theorem low_rate (hc : 6000 ≤ c) (hd : 1.53 ≤ avg c y) :
    1.75 ≤ rate c y := by
  by_contra! h
  have hc' : 1 ≤ c := by omega
  have ha := upper_line (by omega : 5 ≤ c) y (d:=1.53 - 1.75/4) (by norm_num)
  have hr (j : ℕ) (hj : j < c) : (2:ℝ)^j * law c y (j+1) ≤ 1.75 * law c y j :=
    (ratio_upper hc' hj y).trans (mul_le_mul_of_nonneg_right h.le (law_pos hc' y j).le)
  have h0 := hr 0 (by omega)
  have h1 := hr 1 (by omega)
  have h2 := hr 2 (by omega)
  have h3 := hr 3 (by omega)
  norm_num [sum_range_succ] at ha h0 h1 h2 h3
  linarith only [ha,h0,h1,h2,h3,hd,moment_le hc' y,h,law_pos hc' y 0]

theorem low_atom (hc : 6000 ≤ c) (hd : 1.53 ≤ avg c y) :
    law c y 0 ≤ 0.22 := by
  have hr := low_rate hc hd
  have ha : ∑ j ∈ range 5, law c y j ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : 5 ≤ c))
      (fun j _ _ => (law_pos (by omega : 1 ≤ c) y j).le)).trans_eq (law_total (by omega) y)
  have h0 := ratio_lower hc (j:=0) (by decide) hr
  have h1 := ratio_lower hc (j:=1) (by decide) hr
  have h2 := ratio_lower hc (j:=2) (by decide) hr
  have h3 := ratio_lower hc (j:=3) (by decide) hr
  norm_num [sum_range_succ] at ha h0 h1 h2 h3
  linarith only [ha,h0,h1,h2,h3]

theorem high_rate (hc : 6000 ≤ c) (hd : 1.86 ≤ avg c y) :
    2.2 ≤ rate c y := by
  by_contra! h
  have hc' : 1 ≤ c := by omega
  have ha := upper_line (by omega : 5 ≤ c) y (d:=1.86 - 2.2/4) (by norm_num)
  have hr (j : ℕ) (hj : j < c) : (2:ℝ)^j * law c y (j+1) ≤ 2.2 * law c y j :=
    (ratio_upper hc' hj y).trans (mul_le_mul_of_nonneg_right h.le (law_pos hc' y j).le)
  have h0 := hr 0 (by omega)
  have h1 := hr 1 (by omega)
  have h2 := hr 2 (by omega)
  have h3 := hr 3 (by omega)
  norm_num [sum_range_succ] at ha h0 h1 h2 h3
  linarith only [ha,h0,h1,h2,h3,hd,moment_le hc' y,h,law_pos hc' y 0]

theorem high_atom (hc : 6000 ≤ c) (hd : 1.86 ≤ avg c y) :
    law c y 0 ≤ 0.14 := by
  have hr := high_rate hc hd
  have ha : ∑ j ∈ range 5, law c y j ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : 5 ≤ c))
      (fun j _ _ => (law_pos (by omega : 1 ≤ c) y j).le)).trans_eq (law_total (by omega) y)
  have h0 := ratio_lower hc (j:=0) (by decide) hr
  have h1 := ratio_lower hc (j:=1) (by decide) hr
  have h2 := ratio_lower hc (j:=2) (by decide) hr
  have h3 := ratio_lower hc (j:=3) (by decide) hr
  norm_num [sum_range_succ] at ha h0 h1 h2 h3
  linarith only [ha,h0,h1,h2,h3]

#print axioms low_atom
#print axioms high_atom
end Response.Zigzag.Replica.Profile
