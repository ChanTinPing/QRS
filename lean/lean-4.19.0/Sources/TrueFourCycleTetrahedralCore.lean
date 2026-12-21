module

public import TrueFourCycleTwoBornColours
@[expose] public section

/-! The second physical exceptional gate into an initial third seed
identifies the true tetrahedral core in the full birth log. No
ordinary-only assumption is placed on later actual births. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem oneExtraFace_full_to_trim {m : ℕ} (L : BirthLog m) (offers : Finset Offer)
    {U : Offer} {x y : ℕ} (hxy : x ≠ y)
    (hU : U ∈ oneExtraFaces L.asEnrollment offers (edge x y)) :
    edge x y ∈ faceEdges U ∧
      faceEdges U ⊆ insert (edge x y) (trimBirthLog L (L.resourceRank (edge x y))).ordinary := by
  classical
  have hM := (Finset.mem_filter.mp hU).2
  have hB : faceEdges U ⊆ insert (edge x y) L.ordinary := by
    intro e he
    by_cases h : e = edge x y
    · simp [h]
    · exact Finset.mem_insert_of_mem (hM.2.1 (Finset.mem_sdiff.mpr ⟨he,by simpa using h⟩))
  exact ⟨hM.1,exceptional_one_extra_to_trim_support L hxy hM.1 hM.2.2.1 hM.2.2.2 hB⟩

theorem actual_two_gates_third_seed_core_tetrahedron
    {m : ℕ} (L : BirthLog m) (T : Offer)
    (hI : L.initial = faceVerts T) (hS : L.seed = faceEdges T)
    {x y : ℕ} (hxy : x ≠ y) (hOne : L.extra ⊆ {edge x y})
    (offers : Finset Offer) (d k : SeedTag L.seed)
    (hx : let Q := trimBirthLog L (L.resourceRank (edge x y));
           (actualOrdinaryCatalogueColourGeometry Q T
             (trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ hOne) hI hS d).colour x = some k)
    (hy : y ∈ L.initial) (hyK : y ∉ edgeEnds k.val)
    {U V : Offer} (hUV : U ≠ V)
    (hU : U ∈ oneExtraFaces L.asEnrollment offers (edge x y))
    (hV : V ∈ oneExtraFaces L.asEnrollment offers (edge x y)) :
    oneExtraFaces L.asEnrollment offers (edge x y) = {U,V} ∧
      ∃ z w, z ≠ w ∧ z ≠ x ∧ z ≠ y ∧ w ≠ x ∧ w ≠ y ∧
      faceVerts U = {x,y,z} ∧ faceVerts V = {x,y,w} ∧ faceVerts T = {y,z,w} ∧
      edge x z ∈ L.ordinary ∧ edge x w ∈ L.ordinary ∧
      edge y z ∈ L.ordinary ∧ edge y w ∈ L.ordinary ∧ edge z w ∈ L.ordinary := by
  classical
  let R := L.resourceRank (edge x y)
  let Q := trimBirthLog L R
  let hP := trimBirthLog_pivots_ordinary_at_unique_extra_rank L (edge x y) hOne
  let G := actualOrdinaryCatalogueColourGeometry Q T hP hI hS d
  have hY : G.colour y = none := (G.seed_none y).mp hy
  have hD (A : Offer) (hA : A ∈ oneExtraFaces L.asEnrollment offers (edge x y)) :
      edge x y ∈ faceEdges A ∧ faceEdges A ⊆ insert (edge x y) Q.ordinary :=
    oneExtraFace_full_to_trim L offers hxy hA
  refine ⟨?_,?_⟩
  · symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro A hA
      simp only [Finset.mem_insert,Finset.mem_singleton] at hA
      rcases hA with rfl | rfl <;> assumption
    · simpa [hUV] using one_extra_faces_card L.asEnrollment offers x y
  · obtain ⟨z,w,hzw,hzx,hzy,hwx,hwy,hVU,hVV,hVT,hXZ,hXW,hYZ,hYW,hZW⟩ :=
      real_third_seed_two_offers_force_tetrahedron Q T hP hI hS d hxy hx hY hyK hUV
        (hD U hU).1 (hD V hV).1 (hD U hU).2 (hD V hV).2
    have lift (e : Edge) (he : e ∈ Q.ordinary) : e ∈ L.ordinary :=
      ((trimBirthLog_ordinary_iff L R e).mp he).1
    exact ⟨z,w,hzw,hzx,hzy,hwx,hwy,hVU,hVV,hVT,lift _ hXZ,lift _ hXW,
      lift _ hYZ,lift _ hYW,lift _ hZW⟩

end
end JSP960.TrueFourCycle

