module

public import CriticalQueryTrueResidualForestChordSpanningTests
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

def forestChordPieceGraph (F : Finset (V×V)) (key : V→V) : SimpleGraph V where
  Adj a b := a≠b ∧ ∃ e∈F,
    (key e.1=a ∧ key e.2=b) ∨ (key e.2=a ∧ key e.1=b)
  symm := by
    constructor
    intro a b h
    obtain ⟨hN,e,he,h|h⟩:=h
    · exact ⟨hN.symm,e,he,Or.inr ⟨h.2,h.1⟩⟩
    · exact ⟨hN.symm,e,he,Or.inl ⟨h.2,h.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [DecidableEq V] in
theorem forest_chord_piece_edge_witness (P U : Finset V) (F : Finset (V×V)) (key : V→V)
    (hF : ∀ e∈F,e.1∈U ∧ e.2∈U) (a b : ↥P)
    (h : ((forestChordPieceGraph F key).induce (↑P : Set V)).Adj a b) :
    ∃ i∈U,∃ j∈U,key i=a.val ∧ key j=b.val ∧ ((i,j)∈F ∨ (j,i)∈F) := by
  change _ ∧ ∃ e∈F,_ at h
  obtain ⟨_,e,he,h|h⟩:=h
  · exact ⟨e.1,(hF e he).1,e.2,(hF e he).2,h.1,h.2,Or.inl he⟩
  · exact ⟨e.2,(hF e he).2,e.1,(hF e he).1,h.1,h.2,Or.inr he⟩

/-- Select an actual spanning witness from the simple projection of the
multigraph on cut pieces. Parallel chords need not be ignored when the
component has only two vertices; this result handles any ≥3 piece component. -/
theorem forest_chord_piece_component_spanning (P U : Finset V) (F : Finset (V×V)) (key : V→V)
    (hF : ∀ e∈F,e.1∈U ∧ e.2∈U)
    (hP : ((forestChordPieceGraph F key).induce (↑P : Set V)).Connected) :
    ∃ a : V→Option V, ∃ level : V→ℕ,
      (U.filter (fun j=>(a j).isSome)).card=P.card-1 ∧
      ∀ j i,a j=some i → i∈U ∧ j∈U ∧ ((i,j)∈F ∨ (j,i)∈F) ∧
        level (key i)<level (key j) := by
  obtain ⟨r⟩:=hP.nonempty
  exact forest_piece_spanning_test_schedule P U key _ r (fun v=>hP.preconnected v r)
    F (forest_chord_piece_edge_witness P U F key hF)
end
end JSP960.CriticalQuery.FixedSample
