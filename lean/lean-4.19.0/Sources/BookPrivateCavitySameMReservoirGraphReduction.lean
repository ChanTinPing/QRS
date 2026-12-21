module

public import BookPrivateCavitySameMReservoirEntropyScale
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
variable {E : Type*} [DecidableEq E]

def availablePositions (Tri : Finset (Finset E)) (F R : Finset E) : Finset E :=
  R.filter (fun e => Compatible Tri id (insert e F))

def reservoirTriangles (Tri : Finset (Finset E)) (F L : Finset E) : Finset (Finset E) :=
  Tri.filter (fun T => T⊆F∪L)

def privateEdges (F : Finset E) (T : Finset E) : Finset E := T\F

theorem compatible_completion_iff (Tri : Finset (Finset E)) (F L S : Finset E) (hS : S⊆L) :
    Compatible Tri id (F∪S) ↔
      Compatible (reservoirTriangles Tri F L) (privateEdges F) S := by
  have hsub (T : Finset E) : T⊆F∪S ↔ privateEdges F T⊆S := by
    constructor
    · intro h e he
      obtain ⟨hT,hn⟩ := Finset.mem_sdiff.mp he
      exact (Finset.mem_union.mp (h hT)).resolve_left hn
    · intro h e he
      by_cases hef : e∈F
      · exact Finset.mem_union_left _ hef
      · exact Finset.mem_union_right _ (h (Finset.mem_sdiff.mpr ⟨he,hef⟩))
  constructor
  · intro h T hT hbad
    exact h T (Finset.mem_filter.mp hT).1 ((hsub T).mpr hbad)
  · intro h T hT hbad
    have hel : T⊆F∪L := by
      intro e he
      exact Finset.mem_union.mpr ((Finset.mem_union.mp (hbad he)).imp id (fun hh => hS hh))
    exact h T (Finset.mem_filter.mpr ⟨hT,hel⟩) ((hsub T).mp hbad)

theorem completion_occupied_allowed (Tri : Finset (Finset E)) (F R S : Finset E) (hS : S⊆R)
    (hc : Compatible Tri id (F∪S)) :
    S⊆availablePositions Tri F R := by
  intro e he
  refine Finset.mem_filter.mpr ⟨hS he,compatible_mono _ _ _ _ hc ?_⟩
  exact Finset.insert_subset (Finset.mem_union_right _ he) (Finset.subset_union_left)

theorem reservoir_constraint_width (Tri : Finset (Finset E)) (F R : Finset E)
    (hTri : ∀ T∈Tri,T.card=3)
    (hF : Compatible Tri id F) :
    let L := availablePositions Tri F R
    ∀ T∈reservoirTriangles Tri F L,
      (privateEdges F T)⊆L ∧ 2≤(privateEdges F T).card ∧ (privateEdges F T).card≤3 := by
  let L := availablePositions Tri F R
  change ∀ T∈reservoirTriangles Tri F L, (privateEdges F T)⊆L ∧ 2≤(privateEdges F T).card ∧ (privateEdges F T).card≤3
  intro T hT
  obtain ⟨hTm,hTL⟩ := Finset.mem_filter.mp hT
  have hsub : privateEdges F T⊆L := by
    intro x hx
    obtain ⟨hTx,hFx⟩ := Finset.mem_sdiff.mp hx
    exact (Finset.mem_union.mp (hTL hTx)).resolve_left hFx
  have hUpper : (privateEdges F T).card≤3 := (Finset.card_le_card Finset.sdiff_subset).trans_eq (hTri T hTm)
  have hLower : 2≤(privateEdges F T).card := by
    by_contra h
    have h' : (privateEdges F T).card=0 ∨ (privateEdges F T).card=1 := by omega
    rcases h' with h0|h1
    · have hempty := Finset.card_eq_zero.mp h0
      apply hF T hTm
      intro e he
      by_contra hne
      have hm := Finset.mem_sdiff.mpr ⟨he,hne⟩
      change e∈privateEdges F T at hm
      rw [hempty] at hm
      exact Finset.not_mem_empty e hm
    · obtain ⟨x,hx⟩ := Finset.card_eq_one.mp h1
      have hL : x∈L := hsub (hx ▸ Finset.mem_singleton_self x)
      have hValid := (Finset.mem_filter.mp hL).2
      apply hValid T hTm
      intro e he
      by_cases hIn : e∈F
      · exact Finset.mem_insert_of_mem hIn
      · have hm := Finset.mem_sdiff.mpr ⟨he,hIn⟩
        change e∈privateEdges F T at hm
        rw [hx] at hm
        exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hm))
  exact ⟨hsub,hLower,hUpper⟩

theorem triangles_exact_size_completed (Tri : Finset (Finset E)) (F R : Finset E) (t : ℕ) :
    let L := availablePositions Tri F R
    (R.powerset.filter (fun S => Compatible Tri id (F∪S) ∧ S.card=t)) =
       exactRoster L (reservoirTriangles Tri F L) (privateEdges F) t := by
  let L := availablePositions Tri F R
  ext S
  constructor
  · intro h
    obtain ⟨hs,hC,hsize⟩ := Finset.mem_filter.mp h
    have hsub := Finset.mem_powerset.mp hs
    have hSL := completion_occupied_allowed Tri F R S hsub hC
    exact (exactRoster_mem _ _ _ _ _).mpr ⟨hSL,(compatible_completion_iff _ _ _ _ hSL).mp hC,hsize⟩
  · intro h
    obtain ⟨hSL,hC,ht⟩ := (exactRoster_mem _ _ _ _ _).mp h
    have hLR : L⊆R := Finset.filter_subset _ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hSL.trans hLR),
      (compatible_completion_iff _ _ _ _ hSL).mpr hC,ht⟩

end JSP960.BookPrivateCavity.SameM.Reservoir
