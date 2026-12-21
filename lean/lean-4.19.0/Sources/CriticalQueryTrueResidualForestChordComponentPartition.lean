module

public import CriticalQueryTrueResidualForestChordSmallSchedules
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

def forestChordActiveRoots (F : Finset (V×V)) (key : V→V) : Finset V :=
  F.image (fun e=>key e.1) ∪ F.image (fun e=>key e.2)

def forestChordComponentPieces (F : Finset (V×V)) (key : V→V)
    (c : (forestChordPieceGraph F key).ConnectedComponent) : Finset V :=
  (forestChordActiveRoots F key).filter (fun v=>(forestChordPieceGraph F key).connectedComponentMk v=c)

def forestChordComponentEdges (F : Finset (V×V)) (key : V→V)
    (c : (forestChordPieceGraph F key).ConnectedComponent) : Finset (V×V) :=
  F.filter (fun e=>(forestChordPieceGraph F key).connectedComponentMk (key e.1)=c)

theorem forest_chord_edge_same_component (F : Finset (V×V)) (key : V→V)
    (e : V×V) (he : e∈F) :
    (forestChordPieceGraph F key).connectedComponentMk (key e.1)=
      (forestChordPieceGraph F key).connectedComponentMk (key e.2) := by
  by_cases h : key e.1=key e.2
  · rw [h]
  · have hA : (forestChordPieceGraph F key).Adj (key e.1) (key e.2) :=
      ⟨h,e,he,Or.inl ⟨rfl,rfl⟩⟩
    exact SimpleGraph.ConnectedComponent.sound hA.reachable

theorem forest_chord_component_edges_incident (F : Finset (V×V)) (key : V→V)
    (c : (forestChordPieceGraph F key).ConnectedComponent) (e : V×V)
    (he : e∈forestChordComponentEdges F key c) :
    key e.1∈forestChordComponentPieces F key c ∧ key e.2∈forestChordComponentPieces F key c := by
  obtain ⟨hf,hC⟩:=mem_filter.mp he
  exact ⟨mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem _ hf),hC⟩,
    mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem _ hf),
      (forest_chord_edge_same_component F key e hf).symm.trans hC⟩⟩

theorem forest_chord_component_has_edge (F : Finset (V×V)) (key : V→V)
    (c : (forestChordPieceGraph F key).ConnectedComponent)
    (h : (forestChordComponentPieces F key c).Nonempty) :
    (forestChordComponentEdges F key c).Nonempty := by
  obtain ⟨v,hv⟩:=h
  obtain ⟨ha,hC⟩:=mem_filter.mp hv
  rcases mem_union.mp ha with h|h
  · obtain ⟨e,he,hh⟩:=mem_image.mp h
    exact ⟨e,mem_filter.mpr ⟨he,hh ▸ hC⟩⟩
  · obtain ⟨e,he,hh⟩:=mem_image.mp h
    exact ⟨e,mem_filter.mpr ⟨he,(forest_chord_edge_same_component F key e he).trans (hh ▸ hC)⟩⟩

theorem forest_chord_component_connected (F : Finset (V×V)) (key : V→V)
    (c : (forestChordPieceGraph F key).ConnectedComponent)
    (hne : (forestChordComponentPieces F key c).Nonempty) :
    ((forestChordPieceGraph (forestChordComponentEdges F key c) key).induce
      (↑(forestChordComponentPieces F key c) : Set V)).Connected := by
  classical
  let G := forestChordPieceGraph F key
  let P := forestChordComponentPieces F key c
  let G' := forestChordPieceGraph (forestChordComponentEdges F key c) key
  have hAdj (u v : V) (ha : G.Adj u v) (hu : u∈P) : v∈P ∧ G'.Adj u v := by
    obtain ⟨hne,e,he,h|h⟩:=ha
    · have hc : G.connectedComponentMk (key e.1)=c := h.1 ▸ (mem_filter.mp hu).2
      have he' : e∈forestChordComponentEdges F key c := mem_filter.mpr ⟨he,hc⟩
      exact ⟨h.2 ▸ (forest_chord_component_edges_incident F key c e he').2,⟨hne,e,he',Or.inl h⟩⟩
    · have hc₂ : G.connectedComponentMk (key e.2)=c := h.1 ▸ (mem_filter.mp hu).2
      have he' : e∈forestChordComponentEdges F key c := mem_filter.mpr
        ⟨he,(forest_chord_edge_same_component F key e he).trans hc₂⟩
      exact ⟨h.2 ▸ (forest_chord_component_edges_incident F key c e he').1,⟨hne,e,he',Or.inr h⟩⟩
  have hWalk (u v : V) (w : G.Walk u v) (hu : u∈P) (hv : v∈P) :
      (G'.induce (↑P : Set V)).Reachable ⟨u,hu⟩ ⟨v,hv⟩ := by
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons u z v ha w ih =>
      obtain ⟨hz,ha'⟩:=hAdj u z ha hu
      obtain ⟨w'⟩:=ih hz hv
      have hNew : (G'.induce (↑P : Set V)).Adj ⟨u,hu⟩ ⟨z,hz⟩ := ha'
      exact ⟨w'.cons hNew⟩
  obtain ⟨v,hv⟩:=hne
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨v,hv⟩,?_⟩
  intro u
  have hR : G.Reachable v u := SimpleGraph.ConnectedComponent.exact
    ((mem_filter.mp hv).2.trans (mem_filter.mp u.2).2.symm)
  obtain ⟨w⟩:=hR
  exact hWalk v u w hv u.2
end
end JSP960.CriticalQuery.FixedSample
