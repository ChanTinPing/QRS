module

public import TrueFourCycleTetrahedralCore
@[expose] public section

/-! Actual exceptional spokes carry the prefix anchor colour, but the
statement applies to their registry basin in the full mixed sweep. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem actual_ordinary_spoke_registry_seed {m : ℕ} (L : BirthLog m) (R : ℕ)
    (hP : ∀ i, pivotResource (trimBirthLog L R) i ∈ (trimBirthLog L R).ordinary)
    (d k : SeedTag L.seed) {x z : ℕ}
    (hx : vertexColour (BirthLog.ordinaryOnly (trimBirthLog L R) hP)
      (ordinaryOnly_extra_empty _ hP) d x = some k)
    (hxz : edge x z ∈ (trimBirthLog L R).ordinary) :
    registryAncestor L (edge x z) k.val := by
  let Q := trimBirthLog L R
  let A := BirthLog.ordinaryOnly Q hP
  let h0 := ordinaryOnly_extra_empty Q hP
  have hC := ordinary_edgeColour_of_born_endpoint A h0 d k hx hxz
  have hc := edgeColour_ancestor A h0 d (show edge x z ∈ A.ordinary from hxz)
  rw [hC] at hc
  exact trimSeedAncestor_lifts_actual_registry L R hP hc hxz

theorem exceptional_is_member_oneExtraFaces {m : ℕ} (L : BirthLog m)
    (offers : Finset Offer) (x : Edge) (hOne : L.extra ⊆ {x})
    {U : Offer} (hU : U ∈ offers) (hAd : L.asEnrollment.admitted U)
    (hN : ¬ L.asEnrollment.birthFace U) : U ∈ oneExtraFaces L.asEnrollment offers x := by
  classical
  obtain ⟨e,he,hX⟩ := exceptional_has_extra hAd hN
  have hEx := Finset.mem_singleton.mp (hOne hX)
  apply Finset.mem_filter.mpr
  refine ⟨hU,hEx ▸ he,?_,hAd.2,hN⟩
  intro f hf
  obtain ⟨hfT,hfNo⟩ := Finset.mem_sdiff.mp hf
  exact (Finset.mem_union.mp (hAd.1 hfT)).resolve_right (fun h => hfNo (hOne h))

theorem actual_two_same_born_colour_other_seeds_passive
    {m : ℕ} (L : BirthLog m) (T : Offer)
    (hI : L.initial = faceVerts T) (hS : L.seed = faceEdges T)
    {x y : ℕ} (hxy : x ≠ y) (hX : edge x y ∈ L.extra) (hOne : L.extra ⊆ {edge x y})
    (offers : Finset Offer) (d k : SeedTag L.seed)
    (hx : let Q := trimBirthLog L (L.resourceRank (edge x y));
           (actualOrdinaryCatalogueColourGeometry Q T
            (trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ hOne) hI hS d).colour x = some k)
    (hy : let Q := trimBirthLog L (L.resourceRank (edge x y));
           (actualOrdinaryCatalogueColourGeometry Q T
            (trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ hOne) hI hS d).colour y = some k) :
    ∀ a : SeedTag L.seed, a ≠ k → passiveBasinIsolated L offers a.val := by
  classical
  let R := L.resourceRank (edge x y)
  let Q := trimBirthLog L R
  let hP := trimBirthLog_pivots_ordinary_at_unique_extra_rank L (edge x y) hOne
  intro a ha U hU hAd hN f hf hReg
  have hE := exceptional_is_member_oneExtraFaces L offers _ hOne hU hAd hN
  obtain ⟨hXY,hQ⟩ := oneExtraFace_full_to_trim L offers hxy hE
  obtain ⟨z,hzx,hzy,hVs,hXZ,hYZ⟩ := extra_offer_has_ordinary_common_tip Q hxy hXY hQ
  have hv := edge_mem_faceEdges_iff.mp hXY
  have hz : z ∈ faceVerts U := by rw [hVs]; simp
  rw [faceEdges_eq_of_three hv.1 hv.2.1 hz hxy hzx.symm hzy.symm] at hf
  simp only [Finset.mem_insert,Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl
  · have self : registryAncestor L (edge x y) (edge x y) :=
      ⟨Finset.mem_union_right _ hX,(Finset.mem_sdiff.mp hX).1,
        Finset.not_mem_empty _,Relation.ReflTransGen.refl⟩
    have heq := registryAncestor_unique L hReg self
    exact (Finset.mem_sdiff.mp hX).2 (heq ▸ Finset.mem_union_left _ a.property)
  · exact ha (Subtype.ext (registryAncestor_unique L hReg
      (actual_ordinary_spoke_registry_seed L R hP d k hx hXZ)))
  · exact ha (Subtype.ext (registryAncestor_unique L hReg
      (actual_ordinary_spoke_registry_seed L R hP d k hy hYZ)))

end
end JSP960.TrueFourCycle

