module

public import TrueFourCycleNativeActualThirdSeedShortGate
@[expose] public section

/-! The physical third-seed contact either has a genuine open
rim of length at least three or already has both tetrahedron gates.
The theorem retains the actual ancestry size of its nonempty arm. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

private theorem seed_ancestor_of_retained_ordinary_root
    {m : ℕ} (L : BirthLog m) {a x : Edge}
    (ha : a∈L.seed) (hA : a∈L.asResourceForest.retain {x}) :
    SeedAncestor L x a := by
  classical
  obtain ⟨_,b,hb,hPath⟩ := Finset.mem_filter.mp hA
  have hB : b=x := Finset.mem_singleton.mp hb
  subst b
  exact ⟨ha,Relation.ReflTransGen.mono (r := Function.swap L.asResourceForest.step)
      (p := L.asResourceForest.upOutside ∅)
      (fun z y hz => ⟨hz.2.1, hz.1, Finset.notMem_empty _, Finset.notMem_empty _, hz.2.2⟩) x a hPath.swap⟩

private theorem trim_arm_link_lifts_actual {m : ℕ} (L : BirthLog m) (R : ℕ)
    (hP : ∀ i,pivotResource (trimBirthLog L R) i∈(trimBirthLog L R).ordinary)
    {v a x : ℕ}
    (h : ascendingAnchorLink (BirthLog.ordinaryOnly (trimBirthLog L R) hP).asEnrollment v a x) :
    ascendingAnchorLink L.asEnrollment v a x := by
  obtain ⟨⟨hav,hxv,hax,hA,hX,hAX,hS⟩,hR⟩ := h
  have lift (f : Edge) (hf : f∈(trimBirthLog L R).ordinary) : f∈L.ordinary :=
    ((trimBirthLog_ordinary_iff L R f).mp hf).1
  exact ⟨⟨hav,hxv,hax,lift _ hA,lift _ hX,lift _ hAX,hS⟩,hR⟩

set_option maxHeartbeats 16000000 in
theorem actual_third_seed_arm_open_or_tetrahedral
    {m : ℕ} (L : BirthLog m) (T : Offer)
    (hI : L.initial=faceVerts T) (hS : L.seed=faceEdges T)
    {x y : ℕ} (hxy : x≠y) (hX : edge x y∈L.extra) (hOne : L.extra⊆{edge x y})
    (offers : Finset Offer) (d k : SeedTag L.seed)
    (hx : let Q:=trimBirthLog L (L.resourceRank (edge x y));
          (actualOrdinaryCatalogueColourGeometry Q T
            (trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ hOne) hI hS d).colour x=some k)
    (hy : y∈L.initial) (hyK : y∉edgeEnds k.val)
    (hOffers : ∀ W : Offer,faceEdges W⊆L.host → W≠T → W∈offers)
    {U : Offer} (hU : U∈oneExtraFaces L.asEnrollment offers (edge x y)) :
    let R := L.resourceRank (edge x y)
    let Q := trimBirthLog L R
    let hP := trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ hOne
    let A := BirthLog.ordinaryOnly Q hP
    ∃ (v a : ℕ) (P : SeedAnchoredRimArm A.asEnrollment v a x),
      faceVerts U={x,y,v} ∧ faceVerts T={v,a,y} ∧ A.rank v=0 ∧ A.rank a=0 ∧
      edge v a=k.val ∧ y∉a::P.rest ∧
      (a::P.rest).length≤(A.asResourceForest.retain {edge v x}).card ∧
      (2≤P.rest.length ∨ ∃ V∈oneExtraFaces L.asEnrollment offers (edge x y),V≠U ∧ faceVerts V={x,y,a}) := by
  classical
  intro R Q hP A
  let h0 : A.extra=∅ := ordinaryOnly_extra_empty Q hP
  let G := actualOrdinaryCatalogueColourGeometry Q T hP hI hS d
  change G.colour x=some k at hx
  have hxCol : vertexColour A h0 d x=some k := hx
  have hyCol : G.colour y=none := (G.seed_none y).mp hy
  obtain ⟨hXY,hSUP⟩ := oneExtraFace_full_to_trim L offers hxy hU
  obtain ⟨v,hvx,hvy,hUV,hXV,hYV⟩ := extra_offer_has_ordinary_common_tip Q hxy hXY hSUP
  have hV : v∈edgeEnds k.val := G.third_seed_can_only_close_through_own_endpoints hx hyCol hyK hXV hYV
  have hvI : v∈A.initial := G.ends_subset _ hV
  have hv : A.rank v=0 := A.initRank _ hvI
  have hyR : A.rank y=0 := A.initRank _ hy
  have hVX : edge v x ∈ A.ordinary := by rw [edge_comm]; exact hXV
  obtain ⟨a,P,ha,hSeed,hRet,hLen⟩ :=
    actual_ordinary_spoke_arm_uses_only_tip_ancestors A (pivotResource_ordinary A h0) hv x hVX
  have hRootCol : edge v a=k.val :=
    seedAncestors_unique A (seed_ancestor_of_retained_ordinary_root A hSeed (hRet a List.mem_cons_self))
      (by
        have h : edgeColour A h0 d (edge x v)=k :=
          ordinary_edgeColour_of_born_endpoint A h0 d k hxCol hXV
        rw [edge_comm] at h
        exact h ▸ edgeColour_ancestor A h0 d hVX)
  have hay : a≠y := by
    intro h
    apply hyK
    rw [←hRootCol, h]
    simp
  have hav : a≠v := (edge_mem_faceEdges_iff.mp (show edge v a∈faceEdges T from hS ▸ hSeed)).2.2.symm
  have hT : faceVerts T={v,a,y} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro f hf
      have h := edge_mem_faceEdges_iff.mp (show edge v a∈faceEdges T from hS ▸ hSeed)
      simp only [Finset.mem_insert,Finset.mem_singleton] at hf
      rcases hf with rfl|rfl|rfl
      · exact h.1
      · exact h.2.1
      · exact hI ▸ hy
    · rw [faceVerts_card]
      simp [hav.symm,hvy,hay]
  have hAsc := ordinaryAnchorLink_simple_from_rank_zero hv ha P.rest P.edges P.simple
  have rankTail (b : ℕ) (l : List ℕ) (hB : (b::l).IsChain (ascendingAnchorLink A.asEnrollment v))
      (z : ℕ) (hz : z∈l) : A.rank b<A.rank z := by
    induction l generalizing b with
    | nil => exact (List.not_mem_nil hz).elim
    | cons t p ih =>
      have h₁ := (List.isChain_cons_cons.mp hB).1.2
      rcases List.mem_cons.mp hz with rfl|hZ
      · exact h₁
      · exact h₁.trans (ih t (List.isChain_cons_cons.mp hB).2 hZ)
  have hNoY : y∉a::P.rest := by
    intro hY
    rcases List.mem_cons.mp hY with e|hY
    · exact hay e.symm
    · have hN : A.rank a<A.rank y :=
        rankTail a P.rest hAsc y hY
      omega
  refine ⟨v,a,P,hUV,hT,hv,ha,hRootCol,hNoY,hLen,?_⟩
  have hEnd := P.endAt
  cases he : P.rest with
  | nil =>
    rw [he,List.getLast?_singleton,Option.some.injEq] at hEnd
    have hxInit : x∈A.initial := by
      rw [←hEnd]
      exact hI.symm ▸ (edge_mem_faceEdges_iff.mp (show edge v a∈faceEdges T from hS ▸ hSeed)).2.1
    have h := (vertexColour_seed_iff A h0 d x).mp hxInit
    rw [hxCol] at h
    cases h
  | cons b p =>
    cases hp : p with
    | nil =>
      rw [he,hp,List.getLast?_cons_cons,List.getLast?_singleton,Option.some.injEq] at hEnd
      rw [he,hp] at hAsc
      subst b
      have hL : ascendingAnchorLink A.asEnrollment v a x := (List.isChain_cons_cons.mp hAsc).1
      have hL' : ascendingAnchorLink L.asEnrollment v a x := trim_arm_link_lifts_actual L R hP hL
      apply Or.inr
      apply short_third_seed_arm_has_alternate_exceptional_face offers hS hT hv ha hyR hvy hay hxy hL' hUV
      intro W hOrd hWT
      apply hOffers W _ hWT
      intro e he
      rcases Finset.mem_insert.mp (hOrd he) with rfl|h
      · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hX).1).1
      · exact (Finset.mem_filter.mp (L.ordinaryWithin h)).1
    | cons c q => exact Or.inl (by simp)

end
end JSP960.TrueFourCycle

