module

public import ZigzagRepairNextCrossPack
@[expose] public section

/-! Convert the small-occupancy branch into a bound on the number
of shared edges, and hence a lower bound on the packed stars. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition

open Residue Hazard Slots
variable {n b k M : ℕ} {V S D T : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {d : ℝ} {e f : Pair n}

variable {c l K : ℕ} {Q : Finset (Block n)} {W : Block n}

theorem cross_count (hp : P ∈ parts W (c+1) k) (hq : Q ∈ parts V (c+1) l)
    (σ : Equiv.Perm V) (occ : cellOccupancy (crossCells V P Q σ) ≤ K) :
    (internal P ∩ internal (rename σ.symm Q)).card ≤ c*K := by
  have qv (D : Block n) (hD : D ∈ Q) : D ⊆ V :=
    mem_powerset.mp (mem_filter.mp (mem_powerset.mp (mem_filter.mp hq).1 hD)).1
  have pd : (P : Set (Block n)).PairwiseDisjoint id :=
    fun _ hD _ hE ne => (mem_filter.mp hp).2.2.2 _ hD _ hE ne
  have qd : (Q : Set (Block n)).PairwiseDisjoint id :=
    fun _ hD _ hE ne => (mem_filter.mp hq).2.2.2 _ hD _ hE ne
  have pc (D : Block n) (hD : D ∈ P) : D.card ≤ c :=
    Nat.le_of_lt_succ (mem_Ico.mp
      (mem_filter.mp (mem_powerset.mp (mem_filter.mp hp).1 hD)).2).2
  have cap (a : CellWitness (restrictRows V P) Q (Fin n)) (h : a ∈ crossCells V P Q σ) :
      (cellVertices a).card ≤ c := by
    have e := (cellCatalogue_mem V _ a).mp (mem_filter.mp h).1
    exact (card_le_card (e.1.trans inter_subset_left)).trans
      (restrictRows_card_le V P pc _ (cellRow a).property)
  rw [crossResidue_cellPairCount V P Q qv pd qd σ]
  exact (cellPairCount_le_width _ _ cap).trans (Nat.mul_le_mul_left _ occ)

theorem cross_occ_pack (hp : P ∈ parts W (c+1) k) (hq : Q ∈ parts V (c+1) l)
    (hc : 3 ≤ c) (hk : k ≤ n) (hl : l ≤ n) (σ : Equiv.Perm V)
    (hP : (internal P ∩ H).card ≤ M) (hQ : (internal (rename σ.symm Q) ∩ H).card ≤ M)
    (occ : cellOccupancy (crossCells V P Q σ) ≤ K) :
    ∃ U, Pack U ((internal P ∪ internal (rename σ.symm Q)) \ H) c ∧ U.card ≤ 2*n ∧
      (topBlocks P c).card + (topBlocks Q c).card ≤ U.card + (2*M + c*K) := by
  have bound := cross_pack hp (Slots.legal σ.symm hq) hc hk hl hP hQ (cross_count hp hq σ occ)
  rw [topBlocks_rename,show (rename σ.symm (topBlocks Q c)).card = (topBlocks Q c).card by
    exact card_image_of_injective _ (block_inj _)] at bound
  exact bound

#print axioms cross_count
#print axioms cross_occ_pack
end Response.Zigzag.Replica.FibreRepair.Transition