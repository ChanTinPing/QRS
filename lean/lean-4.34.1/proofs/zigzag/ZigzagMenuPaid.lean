module

public import ZigzagMenuQualified
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue Slots
variable {n b k : ℕ} {u B : ℕ → ℕ}

open Witness
variable {D ε : ℝ}

theorem paid_budget (h : Witness.Ready n b D 0.22 0.25 ε)
    (h' : Witness.Ready n b D 0.22 0.5 ε)
    (cost : 1 + 2*(n:ℝ)^(0.21:ℝ) ≤ (n:ℝ)^(0.22:ℝ))
    (gap : (n:ℝ)^(0.4:ℝ) + (n:ℝ)^(0.25:ℝ) ≤ (n:ℝ)^(0.5:ℝ))
    {P : Finset (Block n)}
    (size : P.card ≤ n) (large : (n:ℝ) ≤ 2*points P)
    {N : ℕ} (np : 0 < N)
    (mass : (n:ℝ)^(0.25:ℝ) / 8 ≤ log (N:ℝ) + log (expectedPartitions b P)) :
    Paid P b D (2 / N) ε := by
  have npos : 0 < (n:ℝ) := Nat.cast_pos.mpr h.np
  have vp : 0 < (n:ℝ)^(0.25:ℝ) := by positivity
  have np' : 0 < (N:ℝ) := by positivity
  have ep := expectedPartitions_pos b P
  have near : 2 / (N:ℝ) / expectedPartitions b P ≤ 2 * exp (-((n:ℝ)^(0.25:ℝ)/8)) := by
    have a := exp_le_exp.mpr (neg_le_neg mass)
    rw [exp_neg,exp_add,exp_log np',exp_log ep] at a
    refine le_trans ?_ (mul_le_mul_of_nonneg_left a (show (0:ℝ) ≤ 2 by norm_num))
    exact le_of_eq (by ring)
  have far : (2:ℝ)^holeLimit n * discount (points P) b ≤ exp (-((n:ℝ)^(0.25:ℝ))) := by
    refine le_trans (mul_le_mul_of_nonneg_left (h'.exponent large) (by positivity)) ?_
    have he : (2:ℝ)^holeLimit n ≤ exp ((n:ℝ)^(0.4:ℝ)) := by
      have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
        (show (2:ℝ) ≤ exp 1 by linarith only [add_one_le_exp 1]) (holeLimit n)
      rw [← Real.exp_natCast_mul,mul_one] at ht
      refine ht.trans (exp_le_exp.mpr ?_)
      rw [holeLimit,show (0.40:ℝ) = 0.4 by norm_num]
      exact Nat.floor_le (by positivity)
    refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans ?_
    rw [←exp_add,exp_le_exp]
    linarith only [gap]
  have e : (2:ℝ)^holeLimit n * discount (points P) b + 2 / (N:ℝ) / expectedPartitions b P ≤
      3 * exp (-((n:ℝ)^(0.25:ℝ)/8)) := by
    have l := exp_le_exp.mpr (show -((n:ℝ)^(0.25:ℝ)) ≤ -((n:ℝ)^(0.25:ℝ)/8) by linarith)
    linarith only [near,far,l]
  have k : (P.card+1:ℝ) ≤ exp (1+b) := by
    have r := exp_le_exp.mpr h.logN
    rw [exp_log npos] at r
    have s : (1:ℝ)+1 ≤ exp 1 := add_one_le_exp 1
    rw [exp_add]
    have e' : (1:ℝ) ≤ exp b := one_le_exp_iff.mpr (by positivity)
    linarith only [mul_le_mul_of_nonneg_right s (exp_pos (b:ℝ)).le,r,e',
      Nat.cast_le (α:=ℝ) |>.mpr size]
  have ht : 2 * exp (2*(n:ℝ)^(0.21:ℝ)) ≤ exp ((n:ℝ)^(0.22:ℝ)) := by
    refine (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ exp 1 by linarith only [add_one_le_exp 1])
      (exp_pos _).le).trans ?_
    rw [← exp_add]
    exact exp_le_exp.mpr cost
  unfold Paid
  refine (mul_le_mul_of_nonneg_right ht
    (mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by positivity) (exp_pos _).le)
      (by positivity)))).trans ?_
  rw [←mul_assoc,←mul_assoc]
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left k (exp_pos _).le) (exp_pos _).le) e
    (add_nonneg (mul_nonneg (by positivity) (exp_pos _).le) (by positivity)) (by positivity)) ?_
  rw [←exp_add,←exp_add,mul_left_comm _ (3:ℝ),←exp_add]
  exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [h.costs]))
    (show (0:ℝ) ≤ 3 by norm_num)).trans h.small

#print axioms paid_budget
end Response.Zigzag.Replica.FibreRepair.Transition
