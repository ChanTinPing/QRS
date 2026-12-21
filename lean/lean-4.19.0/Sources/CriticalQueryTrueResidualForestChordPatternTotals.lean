module

public import CriticalQueryTrueResidualForestChordSelectAll
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

def forestChordPatternComponents (F : Finset (V×V)) (key : V→V) :
    Finset (forestChordPieceGraph F key).ConnectedComponent :=
  (forestChordActiveRoots F key).image (forestChordPieceGraph F key).connectedComponentMk

def forestChordPatternTests (F : Finset (V×V)) (key : V→V) : ℕ :=
  ∑ c∈forestChordPatternComponents F key,
    forestChordMinimalTests (forestChordComponentPieces F key c).card
      (decide (2≤(forestChordComponentEdges F key c).card))

def forestChordPatternDefect (F : Finset (V×V)) (key : V→V) : Prop :=
  ∃ c∈forestChordPatternComponents F key,(forestChordComponentPieces F key c).card≠2 ∨
    2≤(forestChordComponentEdges F key c).card

theorem forest_chord_pattern_root_sum (F : Finset (V×V)) (key : V→V) :
    (∑ c∈forestChordPatternComponents F key,(forestChordComponentPieces F key c).card)=
      (forestChordActiveRoots F key).card := by
  classical
  unfold forestChordPatternComponents forestChordComponentPieces
  rw [sum_card_fiberwise_eq_card_filter (forestChordActiveRoots F key)
    ((forestChordActiveRoots F key).image (forestChordPieceGraph F key).connectedComponentMk)
    (forestChordPieceGraph F key).connectedComponentMk]
  have he : ((forestChordActiveRoots F key).filter (fun v=>
      (forestChordPieceGraph F key).connectedComponentMk v∈
        (forestChordActiveRoots F key).image (forestChordPieceGraph F key).connectedComponentMk))=
      forestChordActiveRoots F key := filter_eq_self.mpr (fun v hv=>mem_image_of_mem _ hv)
  rw [he]

theorem forest_chord_pattern_deficit (F : Finset (V×V)) (key : V→V)
    (h : forestChordPatternDefect F key) :
    (forestChordActiveRoots F key).card+1≤2*forestChordPatternTests F key := by
  classical
  unfold forestChordPatternTests
  rw [←forest_chord_pattern_root_sum F key]
  apply forest_chord_total_pattern_defect
  · intro c hc
    obtain ⟨v,hv,hc⟩:=mem_image.mp hc
    exact card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,hc⟩⟩
  · obtain ⟨c,hc,he⟩:=h
    exact ⟨c,hc,he.imp id (fun h=>decide_eq_true h)⟩
end
end JSP960.CriticalQuery.FixedSample
