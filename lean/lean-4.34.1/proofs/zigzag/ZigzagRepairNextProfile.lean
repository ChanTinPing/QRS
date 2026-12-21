module

public import ZigzagRepairNextCharges
@[expose] public section

/-! Numerical profile data used by the overlap estimate. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness

variable {P Q T : Finset (Block n)} {g m : ℕ} {x : ℝ}

def exponentialBill (x : ℝ) (P : Finset (Block n)) :=
  ∑ A ∈ P, (A.card:ℝ) * exp (-2 * score x A.card / A.card)

def capSlope (upper : Bool) : ℝ := if upper then 0.89 else 0.71
def capShare (upper : Bool) : ℝ := if upper then 0.16 else 0.4

structure Profile (P : Finset (Block n)) (b : ℕ) (upper : Bool) : Prop where
  pos : 0 < points P
  cap : ∀ A ∈ P, A.card ≤ b
  low : ∀ A ∈ P, b ≤ 2*A.card
  mean : -0.008 * (points P:ℝ) ≤ log (expectedPartitions b P)
  top : (points (classes P b):ℝ) ≤ capShare upper * points P
  slope : ∀ A ∈ P, score (points P) A.card ≤
    (capSlope upper - (if A.card = b then 0 else 0.34)) * A.card
  tail : exponentialBill (points P) P ≤ 1.85 * points P

variable {upper : Bool}

theorem block_share (low : ∀ A ∈ P, b ≤ 2*A.card) :
    (P.card:ℝ) * b ≤ 2 * points P := by
  have h := sum_le_sum (s:=P) low
  rw [sum_const,Nat.nsmul_eq_mul,←mul_sum] at h
  exact_mod_cast h

theorem points_mono (h : T ⊆ P) : points T ≤ points P :=
  sum_le_sum_of_subset h

theorem Profile.slope_bound (pr : Profile P b upper) (h : T ⊆ P) :
    bill (points P) T ≤ capSlope upper * points T -
      0.34 * (points T - (points (classes T b):ℝ)) := by
  have s (A : Block n) (ha : A ∈ T) :
      score (points P) A.card ≤ capSlope upper * A.card -
        0.34 * ((A.card:ℝ) - (if A.card = b then A.card else 0 : ℝ)) := by
    refine (pr.slope _ (h ha)).trans_eq ?_
    split <;> ring
  have u := sum_le_sum s
  rw [sum_sub_distrib,←mul_sum,←mul_sum,sum_sub_distrib,←sum_filter,←Nat.cast_sum,←Nat.cast_sum] at u
  exact u

theorem Profile.share_bound (pr : Profile P b upper) (h : T ⊆ P) :
    (points (classes T b):ℝ) ≤ capShare upper * points P :=
  (Nat.cast_le.mpr (points_mono (filter_subset_filter _ h))).trans pr.top

end Witness

end Response.Zigzag.Replica.FibreRepair
