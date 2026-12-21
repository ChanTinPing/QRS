module

public import ZigzagRepairNextDistance
@[expose] public section

/-! Expected cost of two distinct independent b-sets meeting in
between three and b-2 vertices. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Distance

variable {j : ℕ}

def rim (n b : ℕ) := b * (n:ℝ) / (2:ℝ)^((b:ℝ)-4)

theorem rim_bound (s : Label n b) (hj : j ≤ b) (hg : b ≤ j + 7) :
    ((slice s j).card:ℝ) * 2^(j.choose 2) ≤ rim n b ^ (b-j) * 2^(b.choose 2) := by
  have h : ((slice s j).card:ℝ) ≤ ((b:ℝ)*n)^(b-j) := by exact_mod_cast close s hj
  apply le_trans (mul_le_mul_of_nonneg_right h (by positivity))
  rw [rim,div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_natCast (2:ℝ) (j.choose 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2),← Real.rpow_natCast (2:ℝ) (b.choose 2)]
  have hj' : (j:ℝ) ≤ b := by exact_mod_cast hj
  have hg' : (b:ℝ) ≤ j+7 := by exact_mod_cast hg
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
  rw [Nat.cast_choose_two,Nat.cast_choose_two,Nat.cast_sub hj]
  nlinarith [mul_nonneg (sub_nonneg.mpr hj') (sub_nonneg.mpr hg')]

theorem far_four (s : Label n b) (hj : 4 ≤ j) (hg : 5*j ≤ b)
    (hn : b ≤ n) (hr : Sharp.ratio n b ≤ 1) :
    ((slice s j).card:ℝ) * 2^(j.choose 2) ≤ (n.choose b:ℝ) * Sharp.ratio n b ^ 4 := by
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
  have hr' : 0 ≤ Sharp.ratio n b := by unfold Sharp.ratio; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr' hr hj)
    (Nat.cast_nonneg (α := ℝ) (n.choose b)))
  apply le_trans (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [Sharp.ratio,div_pow,mul_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  rw [mul_right_comm,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (by positivity)


def middlePrice (n b : ℕ) :=
  rim n b ^ 2 + Sharp.tail n b ^ 7 + expected n b * (base n b ^ 3 + Sharp.ratio n b ^ 4)

theorem middle_nonneg (n b : ℕ) : 0 ≤ middlePrice n b := by
  unfold middlePrice rim Sharp.tail expected base Sharp.ratio
  positivity

theorem slice_price (s : Label n b) (lo : 3 ≤ j) (hi : j+2 ≤ b) (hn : b ≤ n)
    (hr : Sharp.ratio n b ≤ 1) (hc : Sharp.tail n b ≤ 1) (hd : rim n b ≤ 1) :
    ((slice s j).card:ℝ) * 2^(j.choose 2) ≤ middlePrice n b * 2^(b.choose 2) := by
  have a : 0 ≤ rim n b := by unfold rim; positivity
  have u : 0 ≤ Sharp.tail n b := by unfold Sharp.tail; positivity
  have v : 0 ≤ Sharp.ratio n b := by unfold Sharp.ratio; positivity
  have e : 0 ≤ base n b := by unfold base; positivity
  have p : 0 ≤ expected n b := by unfold expected; positivity
  rcases le_total b (5*j) with t|t
  · by_cases l : b ≤ j+7
    · refine (rim_bound s (by omega) l).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      refine (pow_le_pow_of_le_one a hd (by omega : 2 ≤ b-j)).trans ?_
      unfold middlePrice
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
    refine (Sharp.near_bound s (by omega) t).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    refine (pow_le_pow_of_le_one u hc (by omega : 7 ≤ b-j)).trans ?_
    unfold middlePrice
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (show expected n b * (base n b ^ 3 + Sharp.ratio n b ^ 4) ≤ middlePrice n b from
      le_add_of_nonneg_left (by positivity)) (by positivity))
  rw [expected,mul_right_comm,div_mul_cancel₀ _ (by positivity)]
  rcases lo.eq_or_lt with l|l
  · subst j
    exact (base_bound s (by omega) le_rfl hn).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
  exact (far_four s l t hn hr).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))

#print axioms slice_price
end Distance

end Response.Zigzag.Replica.FibreRepair
