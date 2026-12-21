module

public import TrueFourCycleTrimSeedTransport
@[expose] public section

/-! In the true extra-between-two-born-colours case all different
seed basins can only communicate through a unique physical gate at
their common initial anchor. The third seed is genuinely passive. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem ordinary_edgeColour_of_born_endpoint {m : ℕ} (L : BirthLog m) (h0 : L.extra = ∅)
    (d k : SeedTag L.seed) {x y : ℕ}
    (hV : vertexColour L h0 d x = some k) (ho : edge x y ∈ L.ordinary) :
    edgeColour L h0 d (edge x y) = k := by
  have hx : x ∈ edgeEnds (edge x y) := by simp
  have hN : x ∉ L.initial := by
    intro hi
    have hz := (vertexColour_seed_iff L h0 d x).mp hi
    rw [hV] at hz
    cases hz
  obtain ⟨i,hi⟩ := enrolled_nonseed_born L (endpoint_enrolled_of_ordinary L ho hx) hN
  have hV' := vertexColour_at_birth L h0 d i
  rw [hi,hV] at hV'
  exact (edgeColour_preserves_born_endpoint L h0 d _ ho i (hi.symm ▸ hx)).trans
    (Option.some.inj hV').symm

theorem exceptional_one_extra_to_trim_support
    {m : ℕ} (L : BirthLog m) {U : Offer} {x y : ℕ}
    (hxy : x ≠ y) (he : edge x y ∈ faceEdges U)
    (hE : enabled L.seed U = true) (hn : ¬ L.asEnrollment.birthFace U)
    (hS : faceEdges U ⊆ insert (edge x y) L.ordinary) :
    faceEdges U ⊆ insert (edge x y) (trimBirthLog L (L.resourceRank (edge x y))).ordinary := by
  intro f hf
  rcases Finset.mem_insert.mp (hS hf) with rfl | hO
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem ((trimBirthLog_ordinary_iff L _ _).mpr
      ⟨hO,true_exceptional_one_extra_face_rank L hxy he hS hE hn f hf⟩)

theorem actual_two_born_colours_unique_gate_and_passive
    {m : ℕ} (L : BirthLog m) (T : Offer)
    (hI : L.initial = faceVerts T) (hS : L.seed = faceEdges T)
    {x y : ℕ} (hxy : x ≠ y) (hX : edge x y ∈ L.extra) (hOne : L.extra ⊆ {edge x y})
    (offers : Finset Offer) (d k j : SeedTag L.seed) (hkj : k ≠ j)
    (hx : let Q := trimBirthLog L (L.resourceRank (edge x y));
           (actualOrdinaryCatalogueColourGeometry Q T
            (trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ hOne) hI hS d).colour x = some k)
    (hy : let Q := trimBirthLog L (L.resourceRank (edge x y));
           (actualOrdinaryCatalogueColourGeometry Q T
            (trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ hOne) hI hS d).colour y = some j) :
    (oneExtraFaces L.asEnrollment offers (edge x y)).card ≤ 1 ∧
      ∀ a : SeedTag L.seed, a ≠ k → a ≠ j → passiveBasinIsolated L offers a.val := by
  classical
  let R := L.resourceRank (edge x y)
  let Q := trimBirthLog L R
  let hP := trimBirthLog_pivots_ordinary_at_unique_extra_rank L (edge x y) hOne
  let A := BirthLog.ordinaryOnly Q hP
  let h0 := ordinaryOnly_extra_empty Q hP
  let GS := oneExtraFaces L.asEnrollment offers (edge x y)
  have dataIU (U : Offer) (hU : U ∈ GS) :
      edge x y ∈ faceEdges U ∧ faceEdges U ⊆ insert (edge x y) Q.ordinary := by
    have hM := (Finset.mem_filter.mp hU).2
    have hB : faceEdges U ⊆ insert (edge x y) L.ordinary := by
      intro e he
      by_cases h : e = edge x y
      · simp [h]
      · exact Finset.mem_insert_of_mem (hM.2.1 (Finset.mem_sdiff.mpr ⟨he,by simpa using h⟩))
    exact ⟨hM.1,exceptional_one_extra_to_trim_support L hxy hM.1 hM.2.2.1 hM.2.2.2 hB⟩
  constructor
  · by_contra! hC
    obtain ⟨U,hU,V,hV,hNe⟩ := Finset.one_lt_card.mp hC
    exact hNe (real_cross_colour_extra_unique_offer Q T hP hI hS d hxy hkj hx hy
      (dataIU U hU).1 (dataIU V hV).1 (dataIU U hU).2 (dataIU V hV).2)
  · intro a hak haj U hU hAd hN f hf hRoot
    obtain ⟨e,hte,heX⟩ := exceptional_has_extra hAd hN
    have hEx := Finset.mem_singleton.mp (hOne heX)
    have hXY : edge x y ∈ faceEdges U := hEx ▸ hte
    have hGS : U ∈ GS := by
      apply Finset.mem_filter.mpr
      refine ⟨hU,hXY,?_,hAd.2,hN⟩
      intro e he
      obtain ⟨heU,heN⟩ := Finset.mem_sdiff.mp he
      exact (Finset.mem_union.mp (hAd.1 heU)).resolve_right (fun h => heN (hOne h))
    obtain ⟨z,hzx,hzy,hVerts,hxz,hyz⟩ :=
      extra_offer_has_ordinary_common_tip Q hxy hXY (dataIU U hGS).2
    have hEnds := edge_mem_faceEdges_iff.mp hXY
    have hz : z ∈ faceVerts U := by rw [hVerts]; simp
    have hFaces := faceEdges_eq_of_three hEnds.1 hEnds.2.1 hz hxy hzx.symm hzy.symm
    rw [hFaces] at hf
    simp only [Finset.mem_insert,Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · have heR : registryAncestor L (edge x y) (edge x y) :=
        ⟨Finset.mem_union_right _ hX,(Finset.mem_sdiff.mp hX).1,
          Finset.not_mem_empty _,Relation.ReflTransGen.refl⟩
      have heq := registryAncestor_unique L hRoot heR
      exact (Finset.mem_sdiff.mp hX).2 (heq ▸ Finset.mem_union_left _ a.property)
    · have hK : edgeColour A h0 d (edge x z) = k :=
        ordinary_edgeColour_of_born_endpoint A h0 d k hx hxz
      have haK := edgeColour_ancestor A h0 d (show edge x z ∈ A.ordinary from hxz)
      rw [hK] at haK
      exact hak (Subtype.ext (registryAncestor_unique L hRoot
        (trimSeedAncestor_lifts_actual_registry L R hP haK hxz)))
    · have hJ : edgeColour A h0 d (edge y z) = j :=
        ordinary_edgeColour_of_born_endpoint A h0 d j hy hyz
      have haJ := edgeColour_ancestor A h0 d (show edge y z ∈ A.ordinary from hyz)
      rw [hJ] at haJ
      exact haj (Subtype.ext (registryAncestor_unique L hRoot
        (trimSeedAncestor_lifts_actual_registry L R hP haJ hyz)))

end
end JSP960.TrueFourCycle

