module

public import Mathlib.Data.Nat.Choose.Cast
public import Response.Zigzag.Slice
@[expose] public section
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag
variable {n b j : ℕ}

namespace Sharp
def ratio (n b : ℕ) := (b:ℝ)^2 * (2:ℝ)^((b:ℝ)/10) / ((n+1-b:ℕ):ℝ)

def tail (n b : ℕ) := b * (n:ℝ) / (2:ℝ)^(3*(b:ℝ)/5-1/2)

theorem near_bound (s : Label n b) (hj : j ≤ b) (hg : b ≤ 5*j) :
    ((slice s j).card:ℝ) * 2^(j.choose 2) ≤ tail n b ^ (b-j) * 2^(b.choose 2) := by
  have h : ((slice s j).card:ℝ) ≤ ((b:ℝ)*n)^(b-j) := by exact_mod_cast close s hj
  apply le_trans (mul_le_mul_of_nonneg_right h (by positivity))
  rw [tail,div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_natCast (2:ℝ) (j.choose 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2),← Real.rpow_natCast (2:ℝ) (b.choose 2)]
  have hj' : (j:ℝ) ≤ b := by exact_mod_cast hj
  have hg' : (b:ℝ) ≤ 5*j := by exact_mod_cast hg
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
  rw [Nat.cast_choose_two,Nat.cast_choose_two,Nat.cast_sub hj]
  nlinarith [mul_nonneg (sub_nonneg.mpr hj') (sub_nonneg.mpr hg')]

theorem far_bound (s : Label n b) (hj : 2 ≤ j) (hg : 5*j ≤ b)
    (hn : b ≤ n) (hr : ratio n b ≤ 1) :
    ((slice s j).card:ℝ) * 2^(j.choose 2) ≤ (n.choose b:ℝ) * ratio n b ^ 2 := by
  have hk : 0 < ((n+1-b:ℕ):ℝ) := by exact_mod_cast (show 0 < n+1-b by omega)
  have h : ((slice s j).card:ℝ) * ((n+1-b:ℕ):ℝ)^j ≤ (n.choose b:ℝ) * ((b:ℝ)^2)^j := by
    exact_mod_cast (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (show n+1-b ≤ n+1-j by omega) j)).trans (far s (by omega : j ≤ b))
  have ht : (2:ℝ)^(j.choose 2) ≤ ((2:ℝ)^((b:ℝ)/10))^j := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    have hg' : 5*(j:ℝ) ≤ b := by exact_mod_cast hg
    rw [Nat.cast_choose_two]
    nlinarith
  have hr' : 0 ≤ ratio n b := by unfold ratio; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr' hr hj)
    (Nat.cast_nonneg (α := ℝ) (n.choose b)))
  apply le_trans (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [ratio,div_pow,mul_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  rw [mul_right_comm,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (by positivity)
end Sharp
end Response.Zigzag
