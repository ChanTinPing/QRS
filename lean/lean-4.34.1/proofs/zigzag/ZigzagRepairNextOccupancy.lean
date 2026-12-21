module

public import ZigzagRepairNextSeparate
public import ZigzagPosMomWindow
@[expose] public section

/-! A deterministic test decides when to invoke the sparse estimates.
If the union of common classes is small, the two occupancy tests hold
even on different residual vertex sets. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness
variable {P Q : Finset (Block n)} {V : Block n} {g m L : ℕ} {D : ℝ}

theorem Shape.moved (s : Shape P b g) (σ : Equiv.Perm V) : Shape (rename σ P) b g := by
  refine ⟨rename_pairwiseDisjoint V P σ s.dis,(rename_card V P σ).le.trans s.size,?_,?_⟩
  · intro A ha
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
    rw [card_image_of_injective _ (move σ).injective]
    exact s.cap _ hb
  intro A ha
  obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
  rw [card_image_of_injective _ (move σ).injective]
  exact s.gap _ hb

theorem cell_in_pair (V : Block n) (P Q : Finset (Block n)) (τ : Equiv.Perm V)
    {c : CellWitness (restrictRows V P) Q (Fin n)} (h : c ∈ crossCells V P Q τ) :
    ∃ A ∈ P, ∃ U ∈ rename τ.symm Q, cellVertices c ⊆ U ∩ A := by
  obtain ⟨A,ha,eq⟩ := mem_image.mp (show (cellRow c).val ∈ restrictRows V P from (cellRow c).property)
  refine ⟨A,ha,_,mem_image_of_mem _ (cellColumn c).property,?_⟩
  intro x hx
  rw [(mem_filter.mp h).2] at hx
  obtain ⟨hr,hc⟩ := mem_filter.mp hx
  have hm : x ∈ (cellRow c).val := (mem_inter.mp hr).1
  rw [← eq] at hm
  exact mem_inter.mpr ⟨mem_image.mpr ⟨move τ x,hc,move_back τ x⟩,(mem_inter.mp hm).1⟩

theorem Separated.sparse (τ : Equiv.Perm V) (sep : Separated P (rename τ.symm Q) m D)
    (s : Shape P b g) (t : Shape Q b g) (hm : 5*m ≤ 4*b)
    (small : ((shared P (rename τ.symm Q)).card:ℝ)+2*D^5*b ≤ L) :
    sparseSide V P Q b L τ := by
  let C := (crossCells V P Q τ).filter (fun c => 4*b < 5*(cellVertices c).card)
  obtain ⟨Z,size,loc⟩ := sep.cover s (t.moved τ.symm)
  have sub : C.biUnion cellVertices ⊆ shared P (rename τ.symm Q) ∪ Z := by
    intro x hx
    obtain ⟨c,hc,hx⟩ := mem_biUnion.mp hx
    obtain ⟨h₀,hi⟩ := mem_filter.mp hc
    obtain ⟨A,ha,U,hu,h⟩ := cell_in_pair _ _ _ _ h₀
    have e := card_le_card h
    rcases loc A ha U hu (by omega) with eq|short
    · subst U
      exact mem_union_left _ (mem_biUnion.mpr ⟨A,mem_inter.mpr ⟨ha,hu⟩,(mem_inter.mp (h hx)).1⟩)
    exact mem_union_right _ (short (h hx))
  have dis := activeCells_pairwiseDisjoint V (fun i : restrictRows V P => i.val)
    (fun j : Q => j.val) (fun i j ne =>
      restrictRows_disjoint V P s.dis i.property j.property (fun h => ne (Subtype.ext h)))
      (fun i j ne => t.dis i.property j.property (fun h => ne (Subtype.ext h))) τ
  have dC : (C : Set (CellWitness (restrictRows V P) Q (Fin n))).PairwiseDisjoint cellVertices :=
    fun _ hi _ hj ne => dis (mem_filter.mp hi).1 (mem_filter.mp hj).1 ne
  change cellOccupancy C ≤ L
  rw [← cellOccupancy_union dC]
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_add]
  linarith only [small,size]

#print axioms Separated.sparse
end Witness

end Response.Zigzag.Replica.FibreRepair
