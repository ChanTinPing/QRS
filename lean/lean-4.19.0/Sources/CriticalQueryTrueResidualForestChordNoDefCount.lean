module

public import CriticalQueryTrueResidualForestChordNoDefRoots
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem forest_chord_pattern_edges_sum (F : Finset (V×V)) (key : V→V) :
    (∑ c∈forestChordPatternComponents F key,(forestChordComponentEdges F key c).card)=F.card := by
  classical
  let G := forestChordPieceGraph F key
  let S := forestChordPatternComponents F key
  have he : (F.filter (fun e=>G.connectedComponentMk (key e.1)∈S))=F :=
    filter_eq_self.mpr (fun e he=>mem_image_of_mem _ (mem_union_left _ (mem_image_of_mem _ he)))
  change (∑ c∈S,(F.filter (fun e=>G.connectedComponentMk (key e.1)=c)).card)=F.card
  rw [sum_card_fiberwise_eq_card_filter F S (fun e=>G.connectedComponentMk (key e.1)),he]

theorem forest_chord_pattern_tests_no_defect (F : Finset (V×V)) (key : V→V)
    (h : ¬forestChordPatternDefect F key) :
    forestChordPatternTests F key=F.card := by
  classical
  unfold forestChordPatternTests
  rw [←forest_chord_pattern_edges_sum F key]
  apply sum_congr rfl
  intro c hc
  have hP2 : (forestChordComponentPieces F key c).card=2 :=
    not_not.mp (fun hh=>h ⟨c,hc,Or.inl hh⟩)
  have hNot : ¬2≤(forestChordComponentEdges F key c).card := fun hh=>h ⟨c,hc,Or.inr hh⟩
  have hNe : (forestChordComponentEdges F key c).Nonempty := forest_chord_component_has_edge F key c
    (card_pos.mp (by rw [hP2]; decide))
  have hEpos := card_pos.mpr hNe
  have hOne : (forestChordComponentEdges F key c).card=1 := by omega
  simp [forestChordMinimalTests,hP2,hOne]
end
end JSP960.CriticalQuery.FixedSample
