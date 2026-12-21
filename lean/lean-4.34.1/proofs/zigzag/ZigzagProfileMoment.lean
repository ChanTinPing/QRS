module

public import ZigzagProfileLaw
@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.Profile
variable {c j : ℕ} {y : ℝ}

theorem moment_le (hc : 1 ≤ c) (y : ℝ) :
    moment c y ≤ law c y 0 + 2 * rate c y := by
  have h := sum_le_sum (s:=range c) (fun j hj => ratio_upper hc (mem_range.mp hj) y)
  rw [← mul_sum,law_total hc,mul_one] at h
  have hh := sum_range_succ' (fun j => (2:ℝ)^j * law c y j) c
  rw [sum_range_succ] at hh
  simp only [pow_succ,pow_zero,one_mul,mul_right_comm _ (2:ℝ) (law c y _),← sum_mul] at hh
  have := law_pos hc y c
  unfold moment
  linarith only [hh,h,show 0 ≤ (2:ℝ)^c * law c y c by positivity]

theorem tail_line (hj : 5 ≤ j) : (j:ℝ)-1 ≤ (2:ℝ)^j/8 := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [Nat.cast_succ,pow_succ]
    linarith [show (5:ℝ) ≤ j by exact_mod_cast hj]

theorem upper_line (hc : 5 ≤ c) (y : ℝ) {d : ℝ} (hd : 1 ≤ d) :
    avg c y - d - moment c y / 8 ≤
      ∑ j ∈ range 5, ((j:ℝ) - d - 2^j/8)*law c y j := by
  have h : avg c y - d - moment c y / 8 =
      ∑ j ∈ range c, ((j:ℝ) - d - 2^j/8)*law c y j := by
    conv_rhs => simp only [sub_mul,← mul_sum,mul_one,div_mul_eq_mul_div,sum_sub_distrib,
      ← sum_div,law_total (by omega : 1 ≤ c),mul_one]
    rfl
  rw [h,← sum_range_add_sum_Ico _ hc]
  refine add_le_of_nonpos_right (sum_nonpos ?_)
  intro j hj
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((sub_le_sub_left hd _).trans (tail_line (mem_Ico.mp hj).1)))
    (law_pos (by omega : 1 ≤ c) y j).le

theorem lower_line (hc : 7 ≤ c) (y : ℝ) {d : ℝ} (hd : d ≤ 7) :
    ∑ j ∈ range 7, ((j:ℝ) - d)*law c y j ≤ avg c y - d := by
  have h : avg c y - d = ∑ j ∈ range c, ((j:ℝ)-d)*law c y j := by
    simp only [avg,sub_mul,sum_sub_distrib,← mul_sum,law_total (by omega : 1 ≤ c),mul_one]
  rw [h,← sum_range_add_sum_Ico _ hc]
  refine le_add_of_nonneg_right (sum_nonneg ?_)
  intro j hj
  exact mul_nonneg (sub_nonneg.mpr (hd.trans (by exact_mod_cast (mem_Ico.mp hj).1)))
    (law_pos (by omega : 1 ≤ c) y j).le

#print axioms upper_line
#print axioms moment_le
end Response.Zigzag.Replica.Profile
