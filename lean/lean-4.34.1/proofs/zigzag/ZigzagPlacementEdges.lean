module

public import ZigzagTopPlacementGeometry
public import ZigzagPlacementForcedGraph
@[expose] public section

/-! The actual common forced-edge count is the sum of the pair
counts of the active cells. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue

theorem placement_common_edges {x : ℕ} (V : Finset (Fin x)) (rows cols : Finset (Block x))
    (rsub : ∀ D ∈ rows, D ⊆ V)
    (rdis : (rows : Set (Block x)).PairwiseDisjoint id)
    (cdis : (cols : Set (Block x)).PairwiseDisjoint id) (σ : Equiv.Perm V) :
    (internal rows ∩ internal (Slots.rename σ.symm cols)).card =
      cellPairCount (activeCells V (fun i : rows => i.val) (fun j : cols => j.val) σ) := by
  let row (i : rows) := i.val
  let column (i : cols) := i.val
  let A := activeCells V row column σ
  have eq : internal rows ∩ internal (Slots.rename σ.symm cols) =
      A.biUnion (fun c => inside (cellVertices c)) := by
    ext e
    unfold internal
    simp only [mem_inter,mem_biUnion]
    constructor
    · rintro ⟨⟨R,hR,er⟩,⟨D,hD,ec⟩⟩
      obtain ⟨C,hC,rfl⟩ := mem_image.mp hD
      let i : rows := ⟨R,hR⟩
      let j : cols := ⟨C,hC⟩
      let Y := cellIntersection V row column σ i j
      have rev (v : Fin x) (h : v ∈ C.image (Slots.move σ.symm)) : Slots.move σ v ∈ C := by
        obtain ⟨w,hw,rfl⟩ := mem_image.mp h
        have eq : Slots.move σ (Slots.move σ.symm w) = w := by
          simpa only [Equiv.symm_symm] using Slots.move_back σ.symm w
        rw [eq]
        exact hw
      obtain ⟨er₁,er₂⟩ := mem_product.mp (mem_filter.mp er).1
      obtain ⟨ec₁,ec₂⟩ := mem_product.mp (mem_filter.mp ec).1
      have hp (v : Fin x) (hr : v ∈ R) (hc : v ∈ C.image (Slots.move σ.symm)) : v ∈ Y :=
        mem_filter.mpr ⟨mem_inter.mpr ⟨hr,rsub _ hR hr⟩,rev v hc⟩
      have next := (mem_filter.mp er).2
      have yP : ({e.1,e.2} : Finset (Fin x)) ⊆ Y := by
        intro v hv
        rcases mem_insert.mp hv with h|h
        · exact h.symm ▸ hp _ er₁ ec₁
        · exact (mem_singleton.mp h).symm ▸ hp _ er₂ ec₂
      have y2 : 2 ≤ Y.card := by
        have h := card_le_card yP
        rw [card_pair next.ne] at h
        exact h
      let c : CellWitness rows cols (Fin x) := (i,j,Y)
      have cat : c ∈ cellCatalogue V row :=
        (cellCatalogue_mem V row c).mpr ⟨filter_subset _ _,y2⟩
      exact ⟨c,mem_filter.mpr ⟨cat,rfl⟩,mem_filter.mpr ⟨mem_product.mpr ⟨hp _ er₁ ec₁,hp _ er₂ ec₂⟩,next⟩⟩
    · rintro ⟨c,hc,he⟩
      have ee := (mem_filter.mp hc).2
      have one (v : Fin x) (hv : v ∈ cellVertices c) :
          v ∈ row (cellRow c) ∧ v ∈ (column (cellColumn c)).image (Slots.move σ.symm) := by
        rw [ee] at hv
        obtain ⟨hR,hC⟩ := mem_filter.mp hv
        exact ⟨(mem_inter.mp hR).1,mem_image.mpr ⟨Slots.move σ v,hC,Slots.move_back σ v⟩⟩
      obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp he).1
      have lt := (mem_filter.mp he).2
      exact ⟨⟨(cellRow c).val,(cellRow c).property,
        mem_filter.mpr ⟨mem_product.mpr ⟨(one _ h₁).1,(one _ h₂).1⟩,lt⟩⟩,
        ⟨_,mem_image.mpr ⟨(cellColumn c).val,(cellColumn c).property,rfl⟩,
          mem_filter.mpr ⟨mem_product.mpr ⟨(one _ h₁).2,(one _ h₂).2⟩,lt⟩⟩⟩
  have dis : (A : Set (CellWitness rows cols (Fin x))).PairwiseDisjoint cellVertices :=
    activeCells_pairwiseDisjoint V row column
      (fun i j ne => rdis i.property j.property (fun e => ne (Subtype.ext e)))
      (fun i j ne => cdis i.property j.property (fun e => ne (Subtype.ext e))) σ
  have edis : (A : Set (CellWitness rows cols (Fin x))).PairwiseDisjoint (fun c => inside (cellVertices c)) := by
    intro p hp q hq ne
    refine disjoint_left.mpr fun e ep eq => ?_
    exact disjoint_left.mp (dis hp hq ne) (mem_product.mp (mem_filter.mp ep).1).1
      (mem_product.mp (mem_filter.mp eq).1).1
  rw [eq,card_biUnion edis]
  simp only [inside_size,cellPairCount,A,row,column]

end Response.Zigzag.Replica.FibreRepair
