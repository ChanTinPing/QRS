module

public import TerminalDegreeLateEnergyRawC4Geometry
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

def rawPhysicalRimInterior (f : Fin 4↪V) (G : Finset (Finset V)) : Finset (Finset V) :=
  ((Finset.univ.map f).powersetCard 3).filter (fun t=>rawTriangleEdges t⊆G)

def rawFourShell (a b : Bool) : Finset (Finset (Fin 4)) :=
  localRawRim ∪ (if a then {{0,2}} else ∅) ∪ (if b then {{1,3}} else ∅)

set_option maxRecDepth 6000 in
theorem raw_local_edge_cases (S : Finset (Fin 4)) (hS : S.card=2) :
    S∈localRawRim ∨ S={0,2} ∨ S={1,3} := by
  revert S
  decide +revert

set_option maxRecDepth 6000 in
theorem raw_rim_diagonal_neq : ({0,2} : Finset (Fin 4))∉localRawRim ∧
    ({1,3} : Finset (Fin 4))∉localRawRim ∧
    ({0,2} : Finset (Fin 4))≠{1,3} := by
  decide

theorem raw_powerset_map (f : Fin 4↪V) (S : Finset (Fin 4)) (k : ℕ) :
    (S.map f).powersetCard k=(S.powersetCard k).map (rawEdgeMap f) := by
  classical
  ext U
  constructor
  · intro h
    rcases mem_powersetCard.mp h with ⟨hS,hC⟩
    let R := S.filter (fun i=>f i∈U)
    have hEq : R.map f=U := by
      ext x
      constructor
      · rintro h
        obtain ⟨i,hi,rfl⟩ := mem_map.mp h
        exact (mem_filter.mp hi).2
      · intro hx
        obtain ⟨i,hi,rfl⟩ := mem_map.mp (hS hx)
        exact mem_map.mpr ⟨i,mem_filter.mpr ⟨hi,hx⟩,rfl⟩
    refine mem_map.mpr ⟨R,mem_powersetCard.mpr ⟨filter_subset _ _,?_⟩,hEq⟩
    rw [←card_map f,hEq,hC]
  · intro h
    obtain ⟨R,hR,rfl⟩ := mem_map.mp h
    rcases mem_powersetCard.mp hR with ⟨hs,hc⟩
    exact mem_powersetCard.mpr ⟨map_subset_map.mpr hs,by simpa [rawEdgeMap] using hc⟩

theorem raw_physical_interior_eq_chart (f : Fin 4↪V) (G : Finset (Finset V))
    (hR : localRawRim.map (rawEdgeMap f)⊆G) :
    let α := decide ((rawEdgeMap f) {0,2}∈G)
    let β := decide ((rawEdgeMap f) {1,3}∈G)
    rawPhysicalRimInterior f G=(rawLocalInterior (rawFourShell α β)).map (rawEdgeMap f) := by
  classical
  intro α β
  have hLocal (S : Finset (Fin 4)) (hS : S.card=2) :
      rawEdgeMap f S∈G↔S∈rawFourShell α β := by
    rcases raw_local_edge_cases S hS with hr|h|h
    · constructor
      · intro _
        unfold rawFourShell
        exact mem_union_left _ (mem_union_left _ hr)
      · intro _
        exact hR (mem_map.mpr ⟨S,hr,rfl⟩)
    · subst S
      by_cases ha : (rawEdgeMap f) {0,2}∈G <;> by_cases hb : (rawEdgeMap f) {1,3}∈G <;>
        simp [rawFourShell,α,β,ha,hb,raw_rim_diagonal_neq.1,raw_rim_diagonal_neq.2.2]
    · subst S
      by_cases ha : (rawEdgeMap f) {0,2}∈G <;> by_cases hb : (rawEdgeMap f) {1,3}∈G <;>
        simp [rawFourShell,α,β,ha,hb,raw_rim_diagonal_neq.2.1,Ne.symm raw_rim_diagonal_neq.2.2]
  have hEq (S : Finset (Fin 4)) :
      rawTriangleEdges (S.map f)⊆G↔rawTriangleEdges S⊆rawFourShell α β := by
    unfold rawTriangleEdges
    rw [raw_powerset_map f S 2]
    constructor
    · intro h U hu
      exact (hLocal U (mem_powersetCard.mp hu).2).mp (h (mem_map.mpr ⟨U,hu,rfl⟩))
    · intro h u hu
      obtain ⟨U,hU,rfl⟩ := mem_map.mp hu
      exact (hLocal U (mem_powersetCard.mp hU).2).mpr (h hU)
  unfold rawPhysicalRimInterior rawLocalInterior
  rw [raw_powerset_map f univ 3]
  ext t
  simp only [mem_filter,mem_map]
  constructor
  · rintro ⟨⟨S,hS,rfl⟩,hT⟩
    exact ⟨S,⟨hS,(hEq S).mp hT⟩,rfl⟩
  · rintro ⟨S,⟨hS,hT⟩,rfl⟩
    exact ⟨⟨S,hS,rfl⟩,(hEq S).mpr hT⟩

theorem raw_physical_exact_two_per_diagonal (f : Fin 4↪V) (G : Finset (Finset V))
    (hR : localRawRim.map (rawEdgeMap f)⊆G) :
    (rawPhysicalRimInterior f G).card=
      2*((if rawEdgeMap f {0,2}∈G then 1 else 0)+(if rawEdgeMap f {1,3}∈G then 1 else 0)) := by
  rw [raw_physical_interior_eq_chart f G hR,card_map]
  simpa [rawFourShell] using local_raw_interior_diagonal_factor
    (decide ((rawEdgeMap f) {0,2}∈G)) (decide ((rawEdgeMap f) {1,3}∈G))

#print axioms raw_physical_exact_two_per_diagonal
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
