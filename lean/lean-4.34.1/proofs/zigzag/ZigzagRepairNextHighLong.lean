module

public import ZigzagRepairNextHighPrepared
@[expose] public section

/-! The S/2 truncation surcharge cancels the same term in the
near-pair mass. The residual-distance payment absorbs it separately. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness
variable {D ζ v ε : ℝ}
theorem Ready.high_long (h : Ready n b D ζ v ε) {P : Finset (Block n)}
    (size : P.card ≤ n) (large : (n:ℝ) ≤ 2*points P)
    {N : ℕ} (np : 0 < N)
    (hh : Ready n b D ζ 0.75 ε) {S : ℝ} (hm : S/2 + (n:ℝ)^v ≤ (n:ℝ)^(0.75:ℝ))
    (mass : S/2 + (n:ℝ)^v ≤ log (N:ℝ) + log (expectedPartitions b P)) :
    exp (S/2+(n:ℝ)^ζ) * chargeLong P b D (2 / N) ≤ ε := by
  have npos : 0 < (n:ℝ) := Nat.cast_pos.mpr h.np
  have vp : 0 < (n:ℝ)^v := by positivity
  have np' : 0 < (N:ℝ) := by positivity
  have ep := expectedPartitions_pos b P
  have near : 2 / (N:ℝ) / expectedPartitions b P ≤ 2 * exp (-(S/2+(n:ℝ)^v)) := by
    have a := exp_le_exp.mpr (neg_le_neg mass)
    rw [exp_neg,exp_add,exp_log np',exp_log ep] at a
    refine le_trans ?_ (mul_le_mul_of_nonneg_left a (show (0:ℝ) ≤ 2 by norm_num))
    exact le_of_eq (by ring)
  have far := hh.exponent large
  have e : discount (points P) b + 2 / (N:ℝ) / expectedPartitions b P ≤
      3 * exp (-(S/2+(n:ℝ)^v)) := by
    have l := exp_le_exp.mpr (show -((n:ℝ)^(0.75:ℝ)) ≤ -(S/2+(n:ℝ)^v) from neg_le_neg hm)
    linarith only [near,far,l]
  have k : (P.card+1:ℝ) ≤ exp (1+b) := by
    have r := exp_le_exp.mpr h.logN
    rw [exp_log npos] at r
    have s : (1:ℝ)+1 ≤ exp 1 := add_one_le_exp 1
    rw [exp_add]
    have e' : (1:ℝ) ≤ exp b := one_le_exp_iff.mpr (by positivity)
    linarith only [mul_le_mul_of_nonneg_right s (exp_pos (b:ℝ)).le,r,e',
      Nat.cast_le (α:=ℝ) |>.mpr size]
  unfold chargeLong
  rw [←mul_assoc,←mul_assoc]
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left k (exp_pos _).le) (exp_pos _).le) e
    (add_nonneg (exp_pos _).le (by positivity)) (by positivity)) ?_
  rw [←exp_add,←exp_add,mul_left_comm _ (3:ℝ),←exp_add]
  exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [h.costs,vp]))
    (show (0:ℝ) ≤ 3 by norm_num)).trans h.small


#print axioms Ready.high_long

end Witness

end Response.Zigzag.Replica.FibreRepair
