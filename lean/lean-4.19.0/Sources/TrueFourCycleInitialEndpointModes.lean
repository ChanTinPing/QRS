module

public import TrueFourCycleSameBornColour
@[expose] public section

/-! The remaining one-extra endpoint case: a born label and an
initial seed label. A seed endpoint of its own colour leads to no
new cross-colour contact; the third seed endpoint has only its one
or two actual typed gates into the other seed edges. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

private theorem edge_recovered_from_seed_endpoints {m : ℕ} (L : BirthLog m) (k : SeedTag L.seed)
    {y z : ℕ} (hy : y ∈ edgeEnds k.val) (hz : z ∈ edgeEnds k.val) (hne : y ≠ z) :
    edge y z = k.val := by
  have hLt := L.hostCanonical _ (Finset.mem_filter.mp (L.seedWithin k.prop)).1
  simp only [edgeEnds,Finset.mem_insert,Finset.mem_singleton] at hy hz
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
  · exact (hne rfl).elim
  · exact edge_of_le hLt.le
  · rw [edge_comm,edge_of_le hLt.le]
  · exact (hne rfl).elim

theorem actual_own_seed_endpoint_extra_keeps_other_seeds_passive
    {m : ℕ} (L : BirthLog m) (T : Offer)
    (hI : L.initial = faceVerts T) (hS : L.seed = faceEdges T)
    {x y : ℕ} (hxy : x ≠ y) (hX : edge x y ∈ L.extra) (hOne : L.extra ⊆ {edge x y})
    (offers : Finset Offer) (d k : SeedTag L.seed)
    (hx : let Q := trimBirthLog L (L.resourceRank (edge x y));
           (actualOrdinaryCatalogueColourGeometry Q T
            (trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ hOne) hI hS d).colour x = some k)
    (hy : y ∈ edgeEnds k.val) :
    ∀ a : SeedTag L.seed, a ≠ k → passiveBasinIsolated L offers a.val := by
  classical
  let R := L.resourceRank (edge x y)
  let Q := trimBirthLog L R
  let hP := trimBirthLog_pivots_ordinary_at_unique_extra_rank L (edge x y) hOne
  let G := actualOrdinaryCatalogueColourGeometry Q T hP hI hS d
  intro a ha U hU hAd hn f hf hReg
  have hE := exceptional_is_member_oneExtraFaces L offers _ hOne hU hAd hn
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
  · rcases G.branch_rule x z k hXZ hx with hZ | hZ
    · have hZY : edge z y ∈ Q.ordinary := by rw [edge_comm]; exact hYZ
      have hC := actual_ordinary_spoke_registry_seed L R hP d k hZ hZY
      rw [edge_comm z y] at hC
      exact ha (Subtype.ext (registryAncestor_unique L hReg hC))
    · have hE := edge_recovered_from_seed_endpoints L k hy hZ.2 hzy.symm
      have hSeed : k.val ∈ L.asResourceForest.nodes :=
        L.ordinaryWithin (Finset.mem_union_left _ k.property)
      have hK : registryAncestor L k.val k.val :=
        ⟨Finset.mem_union_left _ k.property,hSeed,Finset.not_mem_empty _,Relation.ReflTransGen.refl⟩
      exact ha (Subtype.ext (registryAncestor_unique L (hE ▸ hReg) hK))

/-- With exactly one physical exceptional gate from a born colour
to its third initial seed endpoint, the sole other seed basin
contact is the initial edge of that gate. -/
theorem actual_third_endpoint_single_gate_isolates_other
    {m : ℕ} (L : BirthLog m) (T : Offer)
    (hI : L.initial = faceVerts T) (hS : L.seed = faceEdges T)
    {x y : ℕ} (hxy : x ≠ y) (hX : edge x y ∈ L.extra) (hOne : L.extra ⊆ {edge x y})
    (offers : Finset Offer) (d k : SeedTag L.seed)
    (hx : let Q := trimBirthLog L (L.resourceRank (edge x y));
           (actualOrdinaryCatalogueColourGeometry Q T
            (trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ hOne) hI hS d).colour x = some k)
    (hy : y ∈ L.initial) (hyK : y ∉ edgeEnds k.val)
    (U : Offer) (hU : oneExtraFaces L.asEnrollment offers (edge x y) = {U}) :
    ∃ j : SeedTag L.seed, j ≠ k ∧
      ∀ a : SeedTag L.seed, a ≠ k → a ≠ j → passiveBasinIsolated L offers a.val := by
  classical
  let R := L.resourceRank (edge x y)
  let Q := trimBirthLog L R
  let hP := trimBirthLog_pivots_ordinary_at_unique_extra_rank L (edge x y) hOne
  let G := actualOrdinaryCatalogueColourGeometry Q T hP hI hS d
  have hUU : U ∈ oneExtraFaces L.asEnrollment offers (edge x y) := by rw [hU]; simp
  obtain ⟨hXY,hQ⟩ := oneExtraFace_full_to_trim L offers hxy hUU
  obtain ⟨z,hzx,hzy,hVs,hXZ,hYZ⟩ := extra_offer_has_ordinary_common_tip Q hxy hXY hQ
  have hY : G.colour y = none := (G.seed_none y).mp hy
  have hZ := G.third_seed_can_only_close_through_own_endpoints hx hY hyK hXZ hYZ
  let j : SeedTag L.seed := ⟨edge y z,by
    rw [hS]
    exact edge_mem_faceEdges_iff.mpr ⟨hI ▸ hy,hI ▸ G.ends_subset k hZ,hzy.symm⟩⟩
  have hjk : j ≠ k := by
    intro h
    have hh : j.val = k.val := congrArg Subtype.val h
    apply hyK
    rw [← hh]
    change y ∈ edgeEnds (edge y z)
    simp
  refine ⟨j,hjk,fun a ha haJ U' hu hA hn f hf hReg => ?_⟩
  have hM := exceptional_is_member_oneExtraFaces L offers _ hOne hu hA hn
  rw [hU] at hM
  have hEq : U' = U := Finset.mem_singleton.mp hM
  subst U'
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
  · have hJf : j.val ∈ L.asResourceForest.nodes :=
      L.ordinaryWithin (Finset.mem_union_left _ j.property)
    have hJ : registryAncestor L j.val j.val :=
      ⟨Finset.mem_union_left _ j.property,hJf,Finset.not_mem_empty _,Relation.ReflTransGen.refl⟩
    exact haJ (Subtype.ext (registryAncestor_unique L hReg hJ))

end
end JSP960.TrueFourCycle

