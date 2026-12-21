module

public import ZigzagRepairNextOutside
public import ZigzagRepairNextGap
@[expose] public section

/-! A single choice of scales for the three kinds of witnesses.
The profile gap g can be any sublinear function of b. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness

open Filter

structure Geometry (n b g m : ℕ) (D : ℝ) : Prop where
  large : (2:ℝ)^10 ≤ D
  root : (n:ℝ) = D^40
  dyad : (2:ℝ)^b ≤ D^82
  low : D^79 ≤ (2:ℝ)^b
  small : ((b:ℝ)+1)^2 ≤ D
  half : 2*b ≤ n
  pos : 0 < b
  gap : 1000*g ≤ b
  charge : 82*g+124 ≤ m
  amount : expected n b ≤ D^120

variable {u g m : ℕ} {D : ℝ}

theorem Geometry.one (h : Geometry n b g m D) : 1 ≤ D :=
  le_trans (by norm_num) h.large

theorem Geometry.dp (h : Geometry n b g m D) : 0 < D := zero_lt_one.trans_le h.one

theorem Geometry.short (h : Geometry n b g m D) : (b:ℝ)+1 ≤ D :=
  by nlinarith only [Nat.cast_nonneg (α:=ℝ) b,h.small]

theorem Geometry.middle_rate (h : Geometry n b g m D) (hu : u ≤ b) (hu' : b ≤ u+g) :
    expected n u * exp 1 / D^m ≤ 1/D^2 := by
  have dp := h.dp
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have E : expected n u ≤ D^120 * (D^82)^g := by
    refine (binomial_back hu h.half).trans (mul_le_mul h.amount ?_ (by positivity) (by positivity))
    exact (pow_le_pow_left₀ (by positivity) h.dyad _).trans
      (pow_le_pow_right₀ (one_le_pow₀ h.one) (by omega))
  have d : exp 1 ≤ D := Real.exp_one_lt_d9.le.trans (le_trans (by norm_num) h.large)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul E d (exp_pos _).le (by positivity))
    (by positivity)).trans ?_
  rw [← pow_mul,← pow_add]
  conv_lhs => lhs; rhs; rw [← pow_one D]
  rw [← pow_add,← pow_add]
  exact pow_le_pow_right₀ h.one (by have := h.charge; omega)

theorem Geometry.one_rate (h : Geometry n b g m D) {i j : ℕ} (cap : i ≤ b)
    (near : b ≤ i+g) (sub : j ≤ i) (all : i ≤ j+1) :
    (i.choose j:ℝ) * (n:ℝ)^1 / 2^(j*1) ≤ D^3 / n := by
  have dp := h.dp
  have np : 0 < (n:ℝ) := by rw [h.root]; positivity
  have comb : (i.choose j:ℝ) ≤ D := by
    rcases show i = j ∨ i = j+1 by omega with e | e
    · rw [e,Nat.choose_self,Nat.cast_one]; exact h.one
    rw [e,Nat.choose_succ_self_right,Nat.cast_add,Nat.cast_one]
    exact (add_le_add_left (Nat.cast_le.mpr (sub.trans cap)) _).trans h.short
  have gsmall : (2:ℝ)^(b-j) ≤ D := by
    have gpos : 124 ≤ b ∨ g = 0 := by have := h.gap; omega
    rcases gpos with high|zero
    · apply le_of_pow_le_pow_left₀ (by decide : (82:ℕ) ≠ 0) dp.le
      rw [← pow_mul]
      exact (pow_le_pow_right₀ (by norm_num) (by have := h.gap; omega : (b-j)*82 ≤ b)).trans h.dyad
    rw [zero] at near
    exact (pow_le_pow_right₀ (by norm_num) (by omega : b-j ≤ 10)).trans h.large
  have low : D^78 ≤ (2:ℝ)^j := by
    apply le_of_mul_le_mul_right _ dp
    have hq := h.low
    rw [show 79 = 78+1 from rfl,pow_succ] at hq
    refine hq.trans ?_
    conv_lhs => rhs; rw [← Nat.add_sub_of_le (sub.trans cap)]
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left gsmall (by positivity)
  rw [pow_one,mul_one,div_le_div_iff₀ (by positivity) np,h.root]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right comb (by positivity))
    (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left low (by positivity))
  exact le_of_eq (by ring)

end Witness

end Response.Zigzag.Replica.FibreRepair
