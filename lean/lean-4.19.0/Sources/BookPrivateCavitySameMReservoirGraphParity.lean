module

public import BookPrivateCavitySameMReservoirGraphReduction
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
variable {E V : Type*} [DecidableEq E] [DecidableEq V]

theorem incidenceDegree_union_disjoint (endpoints : E→Finset V) (F S : Finset E)
    (hD : Disjoint F S) (v : V) :
    incidenceDegree endpoints (F∪S) v=incidenceDegree endpoints F v+incidenceDegree endpoints S v := by
  unfold incidenceDegree
  rw [Finset.filter_union,Finset.card_union_of_disjoint]
  exact hD.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

theorem incidenceBoundary_union_disjoint (endpoints : E→Finset V) (F S : Finset E)
    (hD : Disjoint F S) :
    incidenceBoundary endpoints (F∪S)=symmDiff (incidenceBoundary endpoints F) (incidenceBoundary endpoints S) := by
  ext v
  rw [Finset.mem_symmDiff,incidenceBoundary_odd,incidenceBoundary_odd,incidenceBoundary_odd,incidenceDegree_union_disjoint _ _ _ hD]
  omega

theorem parity_residual_iff (endpoints : E→Finset V) (F S : Finset E) (p : Finset V)
    (hD : Disjoint F S) :
    incidenceBoundary endpoints (F∪S)=p ↔
      incidenceBoundary endpoints S=symmDiff (incidenceBoundary endpoints F) p := by
  rw [incidenceBoundary_union_disjoint endpoints F S hD]
  constructor
  · intro h
    rw [←h]
    exact (symmDiff_right_involutive _ _).symm
  · intro h
    rw [h]
    exact symmDiff_right_involutive _ _

def fixedExteriorFullCompletions (Tri : Finset (Finset E)) (endpoints : E→Finset V)
    (F R : Finset E) (m : ℕ) (p : Finset V) : Finset (Finset E) :=
  (F∪R).powerset.filter (fun G =>
    F⊆G ∧ Compatible Tri id G ∧ G.card=m ∧ incidenceBoundary endpoints G=p)

def fixedExteriorReservoirCompletions (Tri : Finset (Finset E)) (endpoints : E→Finset V)
    (F R : Finset E) (m : ℕ) (p : Finset V) : Finset (Finset E) :=
  let L := availablePositions Tri F R
  (exactRoster L (reservoirTriangles Tri F L) (privateEdges F) (m-F.card)).filter
    (fun S => incidenceBoundary endpoints S=symmDiff (incidenceBoundary endpoints F) p)

theorem fixedExterior_completion_card (Tri : Finset (Finset E)) (endpoints : E→Finset V)
    (F R : Finset E) (m : ℕ) (p : Finset V) (hD : Disjoint F R) (hM : F.card≤m) :
    (fixedExteriorFullCompletions Tri endpoints F R m p).card=
      (fixedExteriorReservoirCompletions Tri endpoints F R m p).card := by
  let P := fixedExteriorReservoirCompletions Tri endpoints F R m p
  let Q := fixedExteriorFullCompletions Tri endpoints F R m p
  let L := availablePositions Tri F R
  have hLR : L⊆R := Finset.filter_subset _ _
  have him : P.image (fun S => F∪S)=Q := by
    ext G
    constructor
    · intro hG
      obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hG
      obtain ⟨hs,hp⟩ := Finset.mem_filter.mp hs
      obtain ⟨hSL,hC,ht⟩ := (exactRoster_mem _ _ _ _ _).mp hs
      have hSR : S⊆R := hSL.trans hLR
      have hDis := hD.mono Finset.Subset.rfl hSR
      have hWhole := (compatible_completion_iff _ _ _ _ hSL).mpr hC
      have hSize : (F∪S).card=m := by rw [Finset.card_union_of_disjoint hDis,ht]; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset_union_right hSR),
        Finset.subset_union_left,hWhole,hSize,(parity_residual_iff _ _ _ _ hDis).mpr hp⟩
    · intro hG
      obtain ⟨hGR,hFG,hC,ht,hp⟩ := Finset.mem_filter.mp hG
      have hGR' := Finset.mem_powerset.mp hGR
      let S := G\F
      have hSR : S⊆R := by
        intro e he
        obtain ⟨hg,hf⟩ := Finset.mem_sdiff.mp he
        exact (Finset.mem_union.mp (hGR' hg)).resolve_left hf
      have hDis := hD.mono Finset.Subset.rfl hSR
      have he : F∪S=G := by rw [Finset.union_comm]; exact Finset.sdiff_union_of_subset hFG
      have hWhole : Compatible Tri id (F∪S) := by rwa [he]
      have hSL := completion_occupied_allowed Tri F R S hSR hWhole
      have hSize : S.card=m-F.card := by
        have h1 := Finset.card_union_of_disjoint hDis
        rw [he,ht] at h1
        omega
      have hp' : incidenceBoundary endpoints (F∪S)=p := by rwa [he]
      exact Finset.mem_image.mpr ⟨S,Finset.mem_filter.mpr
        ⟨(exactRoster_mem _ _ _ _ _).mpr ⟨hSL,(compatible_completion_iff _ _ _ _ hSL).mp hWhole,hSize⟩,
          (parity_residual_iff _ _ _ _ hDis).mp hp'⟩,he⟩
  have hinj : Set.InjOn (fun S : Finset E => F∪S) ↑P := by
    intro S hs T ht he
    change F∪S=F∪T at he
    have hS := ((exactRoster_mem _ _ _ _ _).mp (Finset.mem_filter.mp hs).1).1.trans hLR
    have hT := ((exactRoster_mem _ _ _ _ _).mp (Finset.mem_filter.mp ht).1).1.trans hLR
    have h₁ := hD.mono Finset.Subset.rfl hS
    have h₂ := hD.mono Finset.Subset.rfl hT
    ext e
    constructor
    · intro hm
      have hf : e∉F := fun h => Finset.disjoint_left.mp h₁ h hm
      have hp : e∈F∪T := he ▸ Finset.mem_union_right _ hm
      exact (Finset.mem_union.mp hp).resolve_left hf
    · intro hm
      have hf : e∉F := fun h => Finset.disjoint_left.mp h₂ h hm
      have hp : e∈F∪S := he.symm ▸ Finset.mem_union_right _ hm
      exact (Finset.mem_union.mp hp).resolve_left hf
  have h := Finset.card_image_iff.mpr hinj
  rw [him] at h
  exact h

end JSP960.BookPrivateCavity.SameM.Reservoir
