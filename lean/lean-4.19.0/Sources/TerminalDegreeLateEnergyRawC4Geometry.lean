module

public import TerminalDegreeLateEnergyRawC4Drift
public import Mathlib.Data.Fintype.Powerset
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped BigOperators Classical
noncomputable section

def rawTriangleEdges {V : Type*} [DecidableEq V] (S : Finset V) := S.powersetCard 2

def localRawRim : Finset (Finset (Fin 4)) :=
  {{0,1},{1,2},{2,3},{3,0}}

def rawLocalInterior (G : Finset (Finset (Fin 4))) : Finset (Finset (Fin 4)) :=
  ((univ : Finset (Fin 4)).powersetCard 3).filter (fun t=>rawTriangleEdges t⊆G)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem local_raw_interior_diagonal_factor (a b : Bool) :
    (rawLocalInterior (localRawRim ∪ (if a then {{(0:Fin 4),2}} else ∅) ∪
      (if b then {{(1:Fin 4),3}} else ∅))).card =
      2*((if a then 1 else 0)+(if b then 1 else 0)) := by
  cases a <;> cases b <;> decide

set_option maxRecDepth 6000 in
theorem local_raw_rim_hit_table (U : Finset (Fin 4)) (h : U.card≤3) :
    (rawTriangleEdges U∩localRawRim).card≤2 ∧
      ((rawTriangleEdges U∩localRawRim).card=2 ↔ U.card=3) := by
  revert U
  decide +revert

variable {V : Type*} [DecidableEq V]

def rawEdgeMap (f : Fin 4↪V) : Finset (Fin 4) ↪ Finset V :=
  ⟨Finset.map f,Finset.map_injective f⟩

def rawRingPullback (f : Fin 4↪V) (T : Finset V) : Finset (Fin 4) :=
  Finset.univ.filter (fun i=>f i∈T)

theorem rawRingPullback_card (f : Fin 4↪V) (T : Finset V) :
    (rawRingPullback f T).card≤T.card := by
  rw [←Finset.card_map f]
  apply Finset.card_le_card
  intro v hv
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hv
  exact (Finset.mem_filter.mp hi).2

theorem raw_triangle_rim_pullback (f : Fin 4↪V) (T : Finset V) :
    rawTriangleEdges T ∩ localRawRim.map (rawEdgeMap f) =
      (rawTriangleEdges (rawRingPullback f T)∩localRawRim).map (rawEdgeMap f) := by
  ext x
  simp only [Finset.mem_inter,Finset.mem_map]
  constructor
  · rintro ⟨hx,⟨u,hu,rfl⟩⟩
    refine ⟨u,⟨?_,hu⟩,rfl⟩
    have hx' := Finset.mem_powersetCard.mp hx
    apply Finset.mem_powersetCard.mpr
    refine ⟨fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx'.1 (Finset.mem_map.mpr ⟨i,hi,rfl⟩)⟩,?_⟩
    simpa [rawEdgeMap] using hx'.2
  · rintro ⟨u,⟨hu,hRim⟩,rfl⟩
    refine ⟨?_,⟨u,hRim,rfl⟩⟩
    have h := Finset.mem_powersetCard.mp hu
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_,by simpa [rawEdgeMap] using h.2⟩
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    exact (Finset.mem_filter.mp (h.1 hi)).2

theorem raw_triangle_hits_at_most_two_rim (f : Fin 4↪V) (T : Finset V) (hT : T.card=3) :
    (rawTriangleEdges T ∩ localRawRim.map (rawEdgeMap f)).card≤2 ∧
      ((rawTriangleEdges T ∩ localRawRim.map (rawEdgeMap f)).card=2 ↔
        T ⊆ Finset.univ.map f) := by
  rw [raw_triangle_rim_pullback,card_map]
  have hPull : (rawRingPullback f T).card≤3 := (rawRingPullback_card f T).trans_eq hT
  obtain ⟨h2,hEq⟩ := local_raw_rim_hit_table _ hPull
  refine ⟨h2,hEq.trans ?_⟩
  constructor
  · intro hf
    have hs : (rawRingPullback f T).map f ⊆ T := by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hv
      exact (Finset.mem_filter.mp hi).2
    have he : (rawRingPullback f T).map f = T := by
      apply Finset.eq_of_subset_of_card_le hs
      rw [card_map,hf,hT]
    rw [←he]
    exact Finset.map_subset_map.mpr (Finset.subset_univ _)
  · intro hf
    have hs : T ⊆ (rawRingPullback f T).map f := by
      intro v hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp (hf hv)
      exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,rfl⟩
    have H := Finset.card_le_card hs
    rw [hT,card_map] at H
    omega

#print axioms local_raw_interior_diagonal_factor
#print axioms raw_triangle_hits_at_most_two_rim
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
