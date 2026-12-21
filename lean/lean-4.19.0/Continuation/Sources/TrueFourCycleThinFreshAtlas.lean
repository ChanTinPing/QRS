module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshRoster
public import TrueFourCycleIndependentOffShortSoleAliasActualOldSigmaRoleFaces
public import TrueFourCycleIndependentOffRawAtomCleanPrice
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Read the original fresh sole-alias witness for either return
tag. The caller applies the rectangular arm cutoff separately. -/
theorem off_thin_native_fresh_return_full_atlas
    (N d l r k cutoff : ℕ) (G : Graph) (base : Offer)
    (z : DegreeGateHostMarkedObject)
    (hZ : z∈degreeGateNativeMarkedSector N d l r k G)
    (hSel : let s := offNativeSelectedMarkedSector N d l r k cutoff G base ⟨z,hZ⟩
      s=.returnShort ∨ s=.returnLong) :
    let T := liveProposals (physicalCompleteOffers N) G
    ∃ (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
      (t u : Offer) (ht : t∈C.roster) (hu : u∈C.roster),
      degreeGateTyped C T ∧ t≠u ∧ C.physical t=C.physical u ∧
      OffFreshAtlasGeometry C hs t u ht hu ∧
      degreeGateOrderedState (C.φ 0,C.φ 1)=z.1 ∧
      degreeGateOfferAddress C hs t ht=(z.2.1.1,z.2.2) ∧
      degreeGateOfferAddress C hs u hu=(z.2.1.2,z.2.2) := by
  intro T
  let C := degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d
  let hs := degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d
  let J := offNativeSelectedMarkLift N d l r k G base z hZ
  let U := offShortFormalPairSupport C hs J.t J.u J.ht J.hu
  have hF : ((offExposeEndpoints (degreeGateBirthParent J.t))∩
      (offExposeEndpoints (degreeGateBirthParent J.u))).Nonempty ∧
      (offExposeEndpoints (degreeGateBirthParent J.t)).image C.φ=
        (offExposeEndpoints (degreeGateBirthParent J.u)).image C.φ ∧
      U.card-(U.image C.φ).card=1 ∧ J.third∉U.image C.φ := by
    unfold offNativeSelectedMarkedSector OffNativeOrderedMarkLift.sector
      offOriginalMarkedSector offNativeExposureSector at hSel
    dsimp only at hSel
    rcases hSel with hShort|hLong
    · obtain ⟨_,hShare,hEqual,hDef,hFresh,_⟩ :=
        (off_first_return_short_iff _ _ _ _ _ _ _).mp hShort
      exact ⟨of_decide_eq_true hShare,of_decide_eq_true hEqual,hDef,of_decide_eq_false hFresh⟩
    · obtain ⟨_,hShare,hEqual,hDef,hFresh,_⟩ :=
        (off_first_return_long_iff _ _ _ _ _ _ _).mp hLong
      exact ⟨of_decide_eq_true hShare,of_decide_eq_true hEqual,hDef,of_decide_eq_false hFresh⟩
  obtain ⟨hShare',hEqual',hDef',hFresh'⟩ := hF

  have hT : degreeGateTyped C T :=
    degree_gate_layers_typed (degreeGateCoverStart z.1.1 z.1.2 base) T
      (by simp [degreeGateTyped,degreeGateCoverStart]) d
  have hTypeL : C.physical J.t=z.2.2 := congrArg Prod.snd J.addrLeft
  have hTypeR : C.physical J.u=z.2.2 := congrArg Prod.snd J.addrRight
  have hDifferentWords : z.2.1.1≠z.2.1.2 := by
    intro h
    obtain ⟨_,_,hX⟩ := Finset.mem_biUnion.mp hZ
    obtain ⟨⟨m,n⟩,hMN,hObj⟩ := Finset.mem_image.mp hX
    obtain ⟨_,hn,hty,_,_,_⟩ := Finset.mem_filter.mp hMN
    apply hn
    exact Prod.ext ((congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.1) hObj).trans
      (h.trans (congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.2) hObj).symm)) hty
  have hNeParent : degreeGateBirthParent J.t≠degreeGateBirthParent J.u := by
    intro h
    apply hDifferentWords
    have hL := congrArg Prod.fst J.addrLeft
    have hR := congrArg Prod.fst J.addrRight
    have hAddr (x y : Edge) (hx : x ∈ C.graph) (hy : y ∈ C.graph) (he : x = y) :
        degreeGateResourceAddress C hs x hx = degreeGateResourceAddress C hs y hy := by
      subst y
      rfl
    exact hL.symm.trans ((hAddr _ _ (C.live J.t J.ht).1 (C.live J.u J.hu).1 h).trans hR)
  have hNe : offExposeEndpoints (degreeGateBirthParent J.t)≠
      offExposeEndpoints (degreeGateBirthParent J.u) := by
    intro h
    have ha : J.t.a∈offExposeEndpoints (degreeGateBirthParent J.u) := h ▸ (by simp [offExposeEndpoints,degreeGateBirthParent])
    have hb : J.t.b∈offExposeEndpoints (degreeGateBirthParent J.u) := h ▸ (by simp [offExposeEndpoints,degreeGateBirthParent])
    simp only [offExposeEndpoints,degreeGateBirthParent,Prod.fst,Prod.snd,Finset.mem_insert,
      Finset.mem_singleton] at ha hb
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · exact J.t.ab.ne (ha.trans hb.symm)
    · exact hNeParent (Prod.ext ha hb)
    · have h₁ := J.t.ab; have h₂ := J.u.ab; omega
    · exact J.t.ab.ne (ha.trans hb.symm)
  obtain ⟨x,hA,hB,hx,hb,hc,hbc,hMeet,hXY⟩ :=
    off_short_old_ordered_formal_terminals C hs J.t J.u J.ht J.hu hNe hShare' hEqual'
  let b₀ := offShortFormalOther x (degreeGateBirthParent J.t)
  let c₀ := offShortFormalOther x (degreeGateBirthParent J.u)
  have hxc : x≠c₀ := by
    intro h
    exact hXY ((congrArg C.φ h).trans hMeet.symm)
  have hxb : x≠b₀ := fun h=>hXY (congrArg C.φ h)
  have hInject := off_short_single_defect_erase_inj U C.φ b₀ c₀ hb hc hbc hMeet hDef'
  have hPair : OffFreshSolePair C.φ (↑U : Set ℕ) b₀ c₀ := by
    unfold OffFreshSolePair
    refine ⟨hb,hc,hbc,hMeet,?_⟩
    intro p hp q hq he
    change p∈U at hp
    change q∈U at hq
    by_cases hpc : p=c₀
    · subst p
      by_cases hqc : q=c₀
      · exact Or.inl hqc.symm
      · exact Or.inr (Or.inr ⟨rfl,(hInject (Finset.mem_erase.mpr ⟨hqc,hq⟩)
          (Finset.mem_erase.mpr ⟨hbc,hb⟩) (he.symm.trans hMeet.symm))⟩)
    · by_cases hqc : q=c₀
      · subst q
        exact Or.inr (Or.inl ⟨hInject (Finset.mem_erase.mpr ⟨hpc,hp⟩)
          (Finset.mem_erase.mpr ⟨hbc,hb⟩) (he.trans hMeet.symm),rfl⟩)
      · exact Or.inl (hInject (Finset.mem_erase.mpr ⟨hpc,hp⟩) (Finset.mem_erase.mpr ⟨hqc,hq⟩) he)
  have hNot : J.third∉C.φ '' (↑U : Set ℕ) := by
    intro he
    obtain ⟨i,hi,hEq⟩ := he
    exact hFresh' (Finset.mem_image.mpr ⟨i,hi,hEq⟩)
  have hThird : J.third=C.φ J.t.c := by
    change degreeGateThird (degreeGatePaintEdge C.φ (degreeGateBirthParent J.t)) z.2.2=_
    rw [←hTypeL]
    exact degree_gate_painted_birth_third C J.t J.ht
  have hxE : x∈offExposeEndpoints (degreeGateBirthParent J.t) := by rw [hA]; simp
  have hxE' : x∈offExposeEndpoints (degreeGateBirthParent J.u) := by rw [hB]; simp
  have hCanonical (q : Offer) (hxq : x∈offExposeEndpoints (degreeGateBirthParent q)) :
      degreeGateBirthParent q=canonicalEdge x (offShortFormalOther x (degreeGateBirthParent q)) := by
    simp only [offExposeEndpoints,degreeGateBirthParent,Prod.fst,Prod.snd,Finset.mem_insert,
      Finset.mem_singleton] at hxq
    rcases hxq with rfl|rfl
    · simp [degreeGateBirthParent,offShortFormalOther,canonicalEdge,min_eq_left q.ab.le,max_eq_right q.ab.le]
    · simp [degreeGateBirthParent,offShortFormalOther,canonicalEdge,q.ab.ne.symm,
        min_eq_right q.ab.le,max_eq_left q.ab.le]
  have hMarkedFace := off_short_old_painted_sigma_edges C J.t J.ht
  have hxV : C.φ x∈faceVerts (C.physical J.t) := by
    simp only [offExposeEndpoints,degreeGateBirthParent,Prod.fst,Prod.snd,Finset.mem_insert,
      Finset.mem_singleton] at hxE
    rcases hxE with rfl|rfl
    · exact (edge_mem_faceEdges_iff.mp (show edge (C.φ J.t.a) (C.φ J.t.b)∈faceEdges (C.physical J.t) from by rw [hMarkedFace]; simp)).1
    · exact (edge_mem_faceEdges_iff.mp (show edge (C.φ J.t.a) (C.φ J.t.b)∈faceEdges (C.physical J.t) from by rw [hMarkedFace]; simp)).2.1
  have hbV : C.φ b₀∈faceVerts (C.physical J.t) := by
    simp only [offExposeEndpoints,degreeGateBirthParent,Prod.fst,Prod.snd,Finset.mem_insert,
      Finset.mem_singleton] at hxE
    rcases hxE with rfl|rfl
    · simpa [b₀,offShortFormalOther,degreeGateBirthParent] using
        (edge_mem_faceEdges_iff.mp (show edge (C.φ J.t.a) (C.φ J.t.b)∈faceEdges (C.physical J.t) from by rw [hMarkedFace]; simp)).2.1
    · simpa [b₀,offShortFormalOther,degreeGateBirthParent,J.t.ab.ne.symm] using
        (edge_mem_faceEdges_iff.mp (show edge (C.φ J.t.a) (C.φ J.t.b)∈faceEdges (C.physical J.t) from by rw [hMarkedFace]; simp)).1
  have hZX : J.third≠C.φ x := fun h=>hNot ⟨x,hx,h.symm⟩
  have hZB : J.third≠C.φ b₀ := fun h=>hNot ⟨b₀,hb,h.symm⟩
  have hGeo := off_short_shared_mark_atlas_of_sole_painted_fork C hs J.t J.u J.ht J.hu
    x b₀ c₀ J.third hx hxb hxc hPair hNot (hCanonical J.t hxE) (hCanonical J.u hxE')
    hxV hbV (by rw [hThird]; exact (edge_mem_faceEdges_iff.mp (show edge (C.φ J.t.a) (C.φ J.t.c)∈faceEdges (C.physical J.t) from by rw [hMarkedFace]; simp)).2.1)
    hXY hZX hZB
  have hRoot : degreeGateOrderedState (C.φ 0,C.φ 1)=z.1 := by
    obtain ⟨e,he,hX⟩ := Finset.mem_biUnion.mp hZ
    obtain ⟨_,_,hE⟩ := Finset.mem_image.mp hX
    have heq : e=z.1 := congrArg Prod.fst hE
    have hSort : z.1.1≤z.1.2 := heq ▸
      (physicalCompleteGraph_labels N (List.mem_toFinset.mp (Finset.mem_filter.mp he).1)).1.le
    have h0 := (degree_gate_layers_extends (degreeGateCoverStart z.1.1 z.1.2 base) T (Nat.zero_le d)).φ_eq 0 (by change 0<2; decide)
    have h1 := (degree_gate_layers_extends (degreeGateCoverStart z.1.1 z.1.2 base) T (Nat.zero_le d)).φ_eq 1 (by change 1<2; decide)
    rw [h0,h1]
    exact Prod.ext (min_eq_left hSort) (max_eq_right hSort)
  exact ⟨C,hs,J.t,J.u,J.ht,J.hu,hT,J.distinct,hTypeL.trans hTypeR.symm,hGeo,hRoot,J.addrLeft,J.addrRight⟩

/-- Admit the two literal direct words and transport the atlas
exclusions to exactly their native coefficient. -/
theorem off_thin_native_fresh_return_atom_clean
    (N d l r k cutoff : ℕ) (G : Graph) (base : Offer)
    (z : DegreeGateHostMarkedObject)
    (hZ : z∈degreeGateNativeMarkedSector N d l r k G)
    (hSel : let s := offNativeSelectedMarkedSector N d l r k cutoff G base ⟨z,hZ⟩
      s=.returnShort ∨ s=.returnLong) :
    OffNativeRawAtomClean (liveProposals (physicalCompleteOffers N) G) d z := by
  let T := liveProposals (physicalCompleteOffers N) G
  obtain ⟨S,hs,t,u,ht,hu,hT,hNe,hSame,hFresh,hRoot,hL,hR⟩ :=
    off_thin_native_fresh_return_full_atlas N d l r k cutoff G base z hZ hSel
  obtain ⟨e,_,hx⟩ := Finset.mem_biUnion.mp hZ
  obtain ⟨⟨m,n⟩,hMN,hz⟩ := Finset.mem_image.mp hx
  obtain ⟨hPair,_,hType,_,_,_⟩ := Finset.mem_filter.mp hMN
  obtain ⟨hm,hn⟩ := Finset.mem_product.mp hPair
  have h₀ : e=z.1 := congrArg Prod.fst hz
  have h₁ : (m.1,m.2)=(z.2.1.1,z.2.2) :=
    Prod.ext (congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.1) hz)
      (congrArg (fun z : DegreeGateHostMarkedObject=>z.2.2) hz)
  have h₂ : (n.1,n.2)=(z.2.1.2,z.2.2) :=
    Prod.ext (congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.2) hz)
      (hType.symm.trans (congrArg (fun z : DegreeGateHostMarkedObject=>z.2.2) hz))
  have hm' : degreeGateOfferAddress S hs t ht∈degreeGateDirectRoster T d
      (degreeGateOrderedState (S.φ 0,S.φ 1)) none := by
    simpa only [hRoot,hL,←h₀,←h₁] using hm
  have hn' : degreeGateOfferAddress S hs u hu∈degreeGateDirectRoster T d
      (degreeGateOrderedState (S.φ 0,S.φ 1)) none := by
    simpa only [hRoot,hR,←h₀,←h₂] using hn
  have hAtoms := off_fresh_atlas_atom_inputs S hs T hT d t u ht hu hNe hSame hFresh hm' hn'
  have hp : S.physical t=z.2.2 := congrArg Prod.snd hL
  simpa only [OffNativeRawAtomClean,hRoot,hL,hR,hp] using hAtoms

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
