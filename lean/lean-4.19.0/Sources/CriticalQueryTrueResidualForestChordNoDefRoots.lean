module

public import CriticalQueryTrueResidualForestChordPatternTotals
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem forest_chord_component_pieces_eq_edge_roots (F : Finset (V×V)) (key : V→V)
    (c : (forestChordPieceGraph F key).ConnectedComponent) :
    forestChordComponentPieces F key c=forestChordActiveRoots (forestChordComponentEdges F key c) key := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨hM,hc⟩:=mem_filter.mp hv
    rcases mem_union.mp hM with h|h
    · obtain ⟨e,he,hE⟩:=mem_image.mp h
      have he' : e∈forestChordComponentEdges F key c := mem_filter.mpr ⟨he,hE ▸ hc⟩
      exact mem_union_left _ (mem_image.mpr ⟨e,he',hE⟩)
    · obtain ⟨e,he,hE⟩:=mem_image.mp h
      have he' : e∈forestChordComponentEdges F key c := mem_filter.mpr
        ⟨he,(forest_chord_edge_same_component F key e he).trans (hE ▸ hc)⟩
      exact mem_union_right _ (mem_image.mpr ⟨e,he',hE⟩)
  · intro hv
    rcases mem_union.mp hv with h|h
    · obtain ⟨e,he,rfl⟩:=mem_image.mp h
      exact (forest_chord_component_edges_incident F key c e he).1
    · obtain ⟨e,he,rfl⟩:=mem_image.mp h
      exact (forest_chord_component_edges_incident F key c e he).2

/-- If no component is defective then each endpoint belongs to its
own cut piece, including across different chords. -/
theorem forest_chord_nondegenerate_distinct_roots (F : Finset (V×V)) (key : V→V)
    (hGood : ¬forestChordPatternDefect F key) :
    ∀ e∈F,∀ s,∀ f∈F,∀ t,(e,s)≠(f,t) →
      key (forestPairSlots Prod.fst Prod.snd e s)≠key (forestPairSlots Prod.fst Prod.snd f t) := by
  classical
  intro e he s f hf t hn hEq
  let G := forestChordPieceGraph F key
  let c := G.connectedComponentMk (key e.1)
  let E := forestChordComponentEdges F key c
  have hC : c∈forestChordPatternComponents F key :=
    mem_image_of_mem _ (mem_union_left _ (mem_image_of_mem _ he))
  have hP2 : (forestChordComponentPieces F key c).card=2 :=
    not_not.mp (fun he=>hGood ⟨c,hC,Or.inl he⟩)
  have hE1 : E.card≤1 := by
    by_contra! h
    exact hGood ⟨c,hC,Or.inr h⟩
  have he' : e∈E := mem_filter.mpr ⟨he,rfl⟩
  have hCsub (q : V×V) (hq : q∈F) (side : Bool) :
      G.connectedComponentMk (key (forestPairSlots Prod.fst Prod.snd q side))=
        G.connectedComponentMk (key q.1) := by
    cases side
    · rfl
    · exact (forest_chord_edge_same_component F key q hq).symm
  have hf' : f∈E := mem_filter.mpr ⟨hf,by
    rw [←hCsub f hf t,←hEq,hCsub e he s]⟩
  have hef : e=f := card_le_one.mp hE1 e he' f hf'
  subst f
  have heR : key e.1≠key e.2 := by
    intro hh
    have hES : E={e} := by
      ext x
      exact ⟨fun hx=>mem_singleton.mpr (card_le_one.mp hE1 x hx e he'),
        fun hx=>(mem_singleton.mp hx).symm ▸ he'⟩
    rw [forest_chord_component_pieces_eq_edge_roots F key c] at hP2
    change (forestChordActiveRoots E key).card=2 at hP2
    rw [hES] at hP2
    simp [forestChordActiveRoots,hh] at hP2
  cases s <;> cases t <;> simp_all [forestPairSlots]
end
end JSP960.CriticalQuery.FixedSample
