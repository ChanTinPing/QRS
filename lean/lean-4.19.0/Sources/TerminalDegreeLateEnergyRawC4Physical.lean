module

public import TerminalDegreeLateEnergyRawC4Interior
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def rawLiveTriangleRoster (G : Finset (Finset V)) : Finset (Finset V) :=
  (univ.powersetCard 3).filter (fun t=>rawTriangleEdges t⊆G)

def rawRingRim (f : Fin 4↪V) : Finset (Finset V) := localRawRim.map (rawEdgeMap f)

def rawDiagonalNumber (f : Fin 4↪V) (G : Finset (Finset V)) : ℕ :=
  (if rawEdgeMap f {0,2}∈G then 1 else 0)+(if rawEdgeMap f {1,3}∈G then 1 else 0)

def rawOutsideTouch (f : Fin 4↪V) (G : Finset (Finset V)) : ℕ :=
  ((rawLiveTriangleRoster G).filter (fun t=>
    ¬t⊆univ.map f ∧ 0<(rawTriangleEdges t∩rawRingRim f).card)).card

theorem raw_double_hit_roster_eq_interior (f : Fin 4↪V) (G : Finset (Finset V)) :
    (rawLiveTriangleRoster G).filter (fun t=>(rawTriangleEdges t∩rawRingRim f).card=2) =
      rawPhysicalRimInterior f G := by
  ext t
  unfold rawPhysicalRimInterior rawLiveTriangleRoster
  simp only [mem_filter,mem_powersetCard,subset_univ,true_and]
  constructor
  · rintro ⟨⟨h3,hG⟩,h2⟩
    exact ⟨⟨(raw_triangle_hits_at_most_two_rim f t h3).2.mp h2,h3⟩,hG⟩
  · rintro ⟨⟨hSub,h3⟩,hG⟩
    exact ⟨⟨h3,hG⟩,(raw_triangle_hits_at_most_two_rim f t h3).2.mpr hSub⟩

theorem raw_rim_hazard_exact_outside_and_diagonals (f : Fin 4↪V) (G : Finset (Finset V))
    (hR : rawRingRim f⊆G) :
    ((rawLiveTriangleRoster G).filter (fun t=>0<(rawTriangleEdges t∩rawRingRim f).card)).card =
      rawOutsideTouch f G+2*rawDiagonalNumber f G := by
  classical
  let C := rawLiveTriangleRoster G
  let ext := C.filter (fun t=>¬t⊆univ.map f ∧ 0<(rawTriangleEdges t∩rawRingRim f).card)
  let int := C.filter (fun t=>(rawTriangleEdges t∩rawRingRim f).card=2)
  have hUnion : C.filter (fun t=>0<(rawTriangleEdges t∩rawRingRim f).card)=ext∪int := by
    ext t
    simp only [ext,int,mem_filter,mem_union]
    constructor
    · rintro ⟨hC,hHit⟩
      by_cases hSub : t ⊆ univ.map f
      · have h3 := (mem_powersetCard.mp (mem_filter.mp hC).1).2
        exact Or.inr ⟨hC,(raw_triangle_hits_at_most_two_rim f t h3).2.mpr hSub⟩
      · exact Or.inl ⟨hC,hSub,hHit⟩
    · rintro (⟨hC,_,hHit⟩|⟨hC,hTwo⟩)
      · exact ⟨hC,hHit⟩
      · exact ⟨hC,by omega⟩
  have hDis : Disjoint ext int := by
    apply Finset.disjoint_left.mpr
    intro t he hi
    have h3 := (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hi).1).1).2
    exact (mem_filter.mp he).2.1 ((raw_triangle_hits_at_most_two_rim f t h3).2.mp (mem_filter.mp hi).2)
  change (C.filter (fun t=>0<(rawTriangleEdges t∩rawRingRim f).card)).card=ext.card+_
  rw [hUnion,card_union_of_disjoint hDis]
  congr 1
  change ((rawLiveTriangleRoster G).filter _).card=_
  rw [raw_double_hit_roster_eq_interior]
  exact raw_physical_exact_two_per_diagonal f G hR

#print axioms raw_rim_hazard_exact_outside_and_diagonals
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
