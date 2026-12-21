module

public import ZigzagRepairNextProfiles
public import ZigzagRepairNextWindow
@[expose] public section

/-! Numerical preparation for all residues of at least half the
ambient size. The estimates are uniform in the selected matching. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness
open Filter
open scoped Topology

def level (x b : ℕ) := x/(4*b)

structure Ready (n b : ℕ) (D ζ v ε : ℝ) : Prop where
  np : 0 < n
  bp : 1 ≤ b
  logN : log n ≤ (b:ℝ)
  logB : 100000*(1+log b) ≤ (b:ℝ)
  margin : 32000*(b:ℝ)*(1+b) ≤ n
  slots : 32*(b:ℝ)*(2*D^5*b+1) ≤ n
  decay : 32*(b:ℝ)*(n:ℝ)^v ≤ 0.007*n
  costs : (n:ℝ)^ζ + (1+b) + slotExponent b D ≤ (n:ℝ)^v/16
  small : 3*exp (-((n:ℝ)^v)/16) ≤ ε
  loss : 4/D ≤ ε

variable {x : ℕ} {D ζ v ε : ℝ}

theorem level_room (x b : ℕ) : 4*b*level x b ≤ x := Nat.mul_div_le _ _

theorem Ready.wide (h : Ready n b D ζ v ε)
    (large : (n:ℝ) ≤ 2*x) (upper : x ≤ n) : Wide b x := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr h.np
  have xp : 0 < (x:ℝ) := by linarith only [np,large]
  have u := log_le_log xp (Nat.cast_le.mpr upper)
  refine ⟨by exact_mod_cast h.bp,h.logB,?_⟩
  linarith only [mul_le_mul_of_nonneg_left (u.trans h.logN) (Nat.cast_nonneg (α:=ℝ) b),
    h.margin,large]

theorem Ready.cut (h : Ready n b D ζ v ε)
    (large : (n:ℝ) ≤ 2*x) :
    (x:ℝ)/(16*b) + 2*D^5*b ≤ level x b := by
  have bp := h.bp
  have a := Nat.div_add_mod x (4*b)
  have u := Nat.mod_lt x (by omega : 0 < 4*b)
  have r : x ≤ 4*b*level x b + 4*b := by unfold level; omega
  have e := Nat.cast_le (α:=ℝ) |>.mpr r
  push_cast at e
  rw [←le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  linarith only [h.slots,large,e,Nat.cast_nonneg (α:=ℝ) x]

theorem Ready.exponent (h : Ready n b D ζ v ε) (large : (n:ℝ) ≤ 2*x) :
    discount x b ≤ exp (-((n:ℝ)^v)) := by
  have bp := h.bp
  have e : (n:ℝ)^v ≤ 0.007 * ((x:ℝ)/(16*b)) := by
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [h.decay,large]
  exact exp_le_exp.mpr (by linarith only [e])

theorem Ready.long (h : Ready n b D ζ v ε) {P : Finset (Block n)}
    (size : P.card ≤ n) (large : (n:ℝ) ≤ 2*points P)
    {N : ℕ} (np : 0 < N)
    (mass : (n:ℝ)^v / 8 ≤ log (N:ℝ) + log (expectedPartitions b P)) :
    exp ((n:ℝ)^ζ) * chargeLong P b D (2 / N) ≤ ε := by
  have npos : 0 < (n:ℝ) := Nat.cast_pos.mpr h.np
  have vp : 0 < (n:ℝ)^v := by positivity
  have np' : 0 < (N:ℝ) := by positivity
  have ep := expectedPartitions_pos b P
  have near : 2 / (N:ℝ) / expectedPartitions b P ≤ 2 * exp (-((n:ℝ)^v/8)) := by
    have a := exp_le_exp.mpr (neg_le_neg mass)
    rw [exp_neg,exp_add,exp_log np',exp_log ep] at a
    refine le_trans ?_ (mul_le_mul_of_nonneg_left a (show (0:ℝ) ≤ 2 by norm_num))
    exact le_of_eq (by ring)
  have far := h.exponent large
  have e : discount (points P) b + 2 / (N:ℝ) / expectedPartitions b P ≤
      3 * exp (-((n:ℝ)^v/8)) := by
    have l := exp_le_exp.mpr (show -((n:ℝ)^v) ≤ -((n:ℝ)^v/8) by linarith)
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
  exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [h.costs]))
    (show (0:ℝ) ≤ 3 by norm_num)).trans h.small

#print axioms Ready.long
end Witness

end Response.Zigzag.Replica.FibreRepair
