module

public import TrueFourCycleIndependentOffNativeCoefficientSwap
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem off_native_shared_index_swap (L R : DegreeGateWord) (i : ℕ) :
    DegreeGateSharedIndex L R i ↔ DegreeGateSharedIndex R L i := by
  constructor <;> rintro ⟨hL,hR,hE⟩ <;> exact ⟨hR,hL,hE.symm⟩

/-- Swapping actual marks carries the cell (l,r,k) to (r,l,k).
It does not generally preserve the former cell. -/
theorem off_native_swap_cell_mem (N d l r k : ℕ) (G : Graph)
    (z : DegreeGateHostMarkedObject)
    (hz : z∈degreeGateNativeMarkedSector N d l r k G) :
    offNativeSwapMarks z∈degreeGateNativeMarkedSector N d r l k G := by
  obtain ⟨e,he,hx⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨⟨m,n⟩,hM,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hR,hNe,hType,hl,hr,hCut⟩ := Finset.mem_filter.mp hM
  obtain ⟨hm,hn⟩ := Finset.mem_product.mp hR
  apply Finset.mem_biUnion.mpr
  refine ⟨e,he,Finset.mem_image.mpr ⟨(n,m),?_,?_⟩⟩
  · exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hn,hm⟩,Ne.symm hNe,hType.symm,hr,hl,
        fun i => (off_native_shared_index_swap n.1 m.1 i).trans (hCut i)⟩
  · change (e,(n.1,m.1),n.2)=(e,(n.1,m.1),m.2)
    rw [hType]

theorem off_native_swap_cells
    (N d l r k : ℕ) (G : Graph) :
    (degreeGateNativeMarkedSector N d l r k G).map offNativeSwapMarks.toEmbedding =
      degreeGateNativeMarkedSector N d r l k G := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
    exact off_native_swap_cell_mem N d l r k G x hx
  · intro hz
    refine Finset.mem_map.mpr ⟨offNativeSwapMarks z,off_native_swap_cell_mem N d r l k G z hz,?_⟩
    rcases z with ⟨e,⟨u,v⟩,t⟩
    rfl

theorem off_native_swapped_cell_signed_eq
    (N d l r k : ℕ) (G : Graph) (s a : ℝ) :
    (∑ z∈degreeGateNativeMarkedSector N d r l k G,
      degreeGateNativeMarkedCoefficient N d G s a z) =
    ∑ z∈degreeGateNativeMarkedSector N d l r k G,
      degreeGateNativeMarkedCoefficient N d G s a z := by
  rw [←off_native_swap_cells N d l r k G,Finset.sum_map]
  exact Finset.sum_congr rfl fun z _ =>off_native_marked_coefficient_swap N d G s a z

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
