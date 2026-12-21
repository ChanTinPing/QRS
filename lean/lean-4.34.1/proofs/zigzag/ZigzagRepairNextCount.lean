module

public import ZigzagRepairNextOccupancy
@[expose] public section

/-! Slot counts after removing identical classes. Empty restricted
rows can contribute at most one additional position. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness

variable {P Q T : Finset (Block n)} {V S : Block n}

theorem block_count (P : Finset (Block n)) (pd : (P : Set (Block n)).PairwiseDisjoint id)
    (sv : S ⊆ V) (pv : ∀ A ∈ P, A ⊆ V) (ps : ∀ A ∈ P, Disjoint S A) :
    P.card ≤ V.card-S.card+1 := by
  have sub : P.biUnion id ⊆ V \ S := by
    intro x hx
    obtain ⟨A,ha,hx⟩ := mem_biUnion.mp hx
    exact mem_sdiff.mpr ⟨pv A ha hx,disjoint_right.mp (ps A ha) hx⟩
  have bound := card_le_card sub
  rw [card_biUnion pd,card_sdiff_of_subset sv] at bound
  have nonempty : (P.erase ∅).card ≤ ∑ A ∈ P, A.card := by
    calc
      _ = ∑ _ ∈ P.erase ∅, 1 := by simp
      _ ≤ ∑ A ∈ P.erase ∅, A.card := sum_le_sum fun A ha =>
        card_pos.mpr (Finset.ne_empty_iff_nonempty.mp (mem_erase.mp ha).1)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have era : P.card ≤ (P.erase ∅).card + 1 := by
    by_cases h : ∅ ∈ P
    · rw [card_erase_of_mem h]; omega
    rw [erase_eq_of_notMem h]; omega
  exact era.trans (Nat.add_le_add (nonempty.trans bound) le_rfl)

theorem off_union (pd : (P : Set (Block n)).PairwiseDisjoint id) (tp : T ⊆ P)
    {A : Block n} (hA : A ∈ P \ T) : Disjoint (T.biUnion id) A := by
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨B,hB,hx⟩ := mem_biUnion.mp hx
  exact disjoint_left.mp (pd (tp hB) (mem_sdiff.mp hA).1
    (fun e => (mem_sdiff.mp hA).2 (e ▸ hB))) hx hy

theorem off_disjoint (pd : (P : Set (Block n)).PairwiseDisjoint id) (T : Finset (Block n)) :
    ((P \ T : Finset (Block n)) : Set (Block n)).PairwiseDisjoint id :=
  fun _ ha _ hb => pd (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1

theorem restricted_count (pd : (P : Set (Block n)).PairwiseDisjoint id)
    (tp : T ⊆ P) (sv : T.biUnion id ⊆ V) :
    (restrictRows V (P \ T)).card ≤ V.card - (T.biUnion id).card + 1 := by
  refine block_count _ (restrictRows_disjoint V _ (off_disjoint pd T)) sv
    (restrictRows_subset _ _) ?_
  intro A ha
  obtain ⟨B,hB,rfl⟩ := mem_image.mp ha
  exact (off_union pd tp hB).mono_right inter_subset_left

theorem block_image (T : Finset (Block n)) (σ : Equiv.Perm V) :
    (rename σ T).biUnion id = (T.biUnion id).image (move σ) := by
  ext x
  simp only [rename,mem_biUnion,mem_image,id]
  constructor
  · rintro ⟨_,⟨A,ha,rfl⟩,h⟩
    obtain ⟨y,hy,eq⟩ := mem_image.mp h
    exact ⟨y,⟨A,ha,hy⟩,eq⟩
  rintro ⟨y,⟨A,ha,hy⟩,eq⟩
  exact ⟨_,⟨A,ha,rfl⟩,mem_image.mpr ⟨y,hy,eq⟩⟩

theorem col_count (qd : (Q : Set (Block n)).PairwiseDisjoint id)
    (qv : ∀ A ∈ Q, A ⊆ V) (τ : Equiv.Perm V) (tq : rename τ T ⊆ Q) :
    (Q \ rename τ T).card ≤ V.card-(T.biUnion id).card+1 := by
  have sv : (rename τ T).biUnion id ⊆ V := biUnion_subset.mpr fun A ha => qv _ (tq ha)
  have e := block_count _ (off_disjoint qd _) sv (fun A ha => qv _ (mem_sdiff.mp ha).1)
    (fun _ ha => off_union qd tq ha)
  rwa [block_image,card_image_of_injective _ (move τ).injective] at e

end Witness

end Response.Zigzag.Replica.FibreRepair
