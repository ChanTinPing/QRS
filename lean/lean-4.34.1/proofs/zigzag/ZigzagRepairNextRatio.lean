module

public import ZigzagRepairNextSum
@[expose] public section

/-! The exact expectation ratio for an arbitrary common profile. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness

variable {V : Block n} {P Q T : Finset (Block n)} {g m : ℕ} {D : ℝ}

def points (P : Finset (Block n)) := ∑ A ∈ P, A.card

def classCost (s : ℕ) : ℝ := s.factorial * (2:ℝ)^(s.choose 2)

def blockFactor (P : Finset (Block n)) := ∏ A ∈ P, classCost A.card

def sizeFactor (b : ℕ) (P : Finset (Block n)) :=
  ∏ i : Fin (b+1), ((classes P i).card.factorial:ℝ)

def expectedPartitions (b : ℕ) (P : Finset (Block n)) : ℝ :=
  (points P).factorial / (blockFactor P * sizeFactor b P)

theorem blockFactor_pos (P : Finset (Block n)) : 0 < blockFactor P := by
  unfold blockFactor classCost
  exact prod_pos fun A _ => mul_pos (Nat.cast_pos.mpr A.card.factorial_pos) (by positivity)

theorem sizeFactor_pos (b : ℕ) (P : Finset (Block n)) : 0 < sizeFactor b P :=
  prod_pos fun _ _ => Nat.cast_pos.mpr (Nat.factorial_pos _)

theorem expectedPartitions_pos (b : ℕ) (P : Finset (Block n)) : 0 < expectedPartitions b P :=
  div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (mul_pos (blockFactor_pos _) (sizeFactor_pos _ _))

theorem points_eq (d : (P : Set (Block n)).PairwiseDisjoint id) :
    points P = (P.biUnion id).card := (card_biUnion d).symm

theorem blockFactor_eq (d : (P : Set (Block n)).PairwiseDisjoint id) :
    blockFactor P = slotWays P * (2:ℝ)^(internal P).card := by
  rw [← pairColumns_eq_internal _ d]
  unfold pairColumns blockFactor classCost slotWays
  rw [← attach_eq_univ,sum_attach _ (fun A : Block n => A.card.choose 2),prod_mul_distrib,
    Nat.cast_prod,prod_pow_eq_pow_sum]

theorem points_split (h : T ⊆ P) : points (P \ T) + points T = points P := sum_sdiff h

theorem size_split (h : T ⊆ P) (eq : ∀ i, (classes P i).card = (classes Q i).card) :
    sizeFactor b (P \ T) * matchingWays b Q T = sizeFactor b P := by
  unfold matchingWays sizeFactor
  rw [Nat.cast_prod,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have sub : classes T i ⊆ classes P i := filter_subset_filter _ h
  have e : classes (P \ T) i = classes P i \ classes T i := by
    ext A
    simp only [classes,mem_filter,mem_sdiff]
    tauto
  rw [e,card_sdiff_of_subset sub,← eq,← Nat.cast_mul,Nat.factorial_mul_descFactorial (card_le_card sub)]

theorem extraction_ratio (d : (P : Set (Block n)).PairwiseDisjoint id)
    (h : T ⊆ P) (eq : ∀ i, (classes P i).card = (classes Q i).card) :
    (matchingWays b Q T:ℝ) * ((2:ℝ)^(internal T).card * exp (slotExponent b D) *
      (slotWays T:ℝ) * (points P-(T.biUnion id).card).factorial) =
      exp (slotExponent b D) * ((points P).factorial:ℝ) *
        (expectedPartitions b (P \ T) / expectedPartitions b P) := by
  have d' : (T : Set (Block n)).PairwiseDisjoint id :=
    fun _ hi _ hj ne => d (h hi) (h hj) ne
  have x : points P-(T.biUnion id).card = points (P \ T) := by
    rw [← points_eq d']
    exact Nat.sub_eq_of_eq_add (points_split h).symm
  have prod : blockFactor (P \ T) * blockFactor T = blockFactor P := prod_sdiff h
  rw [x,expectedPartitions,expectedPartitions,← prod,← size_split h eq,blockFactor_eq d']
  have hb := (blockFactor_pos (P \ T)).ne'
  have hs := (sizeFactor_pos b (P \ T)).ne'
  have hp : ((points P).factorial:ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
  rw [div_div_eq_mul_div]
  field_simp

#print axioms extraction_ratio
end Witness

end Response.Zigzag.Replica.FibreRepair
