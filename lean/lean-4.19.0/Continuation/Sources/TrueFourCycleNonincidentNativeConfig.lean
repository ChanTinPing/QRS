module

public import TrueFourCycleNonincidentActualCarrier
public import TrueFourCycleNonincidentActualFaceMask
public import TrueFourCycleNativeTerminalEndpoint
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookPrivateCavity
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem native_nonincident_disjoint_partner
    (os : Finset Offer) (e f : Edge)
    (hFour : ({e.1,e.2,f.1,f.2}:Finset ℕ).card=4) :
    f∉forwardBadPartner os e := by
  intro hh
  rcases (forwardBadPartner_mem _ _ _).mp hh with he|⟨T,_,he,hf⟩
  · subst f
    have h : ({e.1,e.2,e.1,e.2}:Finset ℕ).card≤2 := by
      have h2 : ({e.1,e.2}:Finset ℕ).card≤2 := by
        simpa using Finset.card_insert_le e.1 ({e.2}:Finset ℕ)
      have hh : ({e.1,e.2,e.1,e.2}:Finset ℕ)=({e.1,e.2}:Finset ℕ) := by
        ext v
        simp only [Finset.mem_insert,Finset.mem_singleton]
        tauto
      simpa only [hh] using h2
    omega
  · have hSub : ({e.1,e.2,f.1,f.2}:Finset ℕ)⊆faceVerts T := by
      intro v hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      obtain ⟨h1,h2⟩ := face_edge_endpoints he
      obtain ⟨h3,h4⟩ := face_edge_endpoints hf
      rcases hv with rfl|rfl|rfl|rfl <;> assumption
    have h := Finset.card_le_card hSub
    rw [hFour,faceVerts_card] at h
    omega

/-- Live physical roster at the native shared cut, with all other
internal four-vertex offers disabled and the designated pivot kept. -/
noncomputable def real_nonincident_native_config
    {n : ℕ} {a : ℝ} {g : Graph} {z : Offer} {seed : Finset Edge}
    {y : ℕ} (hz : z∈physicalCompleteOffers n)
    (H : NativeTerminalEndpoint n a (physicalCompleteOffers n) g)
    (hLive : Eligible g z) (e f : HostEdge g)
    (hf : f.val∈faceEdges z) (hy : y∉faceVerts z)
    (hyE : y=e.val.1 ∨ y=e.val.2)
    (hSeed : seed⊆within (faceVerts z∪{y}) g.toFinset)
    (hFour : ({e.val.1,e.val.2,f.val.1,f.val.2}:Finset ℕ).card=4) :
    NativeNonincidentCase (OfferType (physicalCompleteOffers n).toList×Bool)
      (⟨z,by simpa using hz⟩,false) z g seed y n := by
  classical
  let full := suffixCatalog (physicalCompleteOffers n) g
  let os := nativeNonincidentMask full (faceVerts z∪{y}) z
  let lab : Fin (Fintype.card (OfferType os))≃OfferType os := (Fintype.equivFin _).symm
  let Z : OfferType os := ⟨z,List.mem_toFinset.mpr ((native_nonincident_mask_mem _ _ _ _).mpr
    ⟨List.mem_toFinset.mp (H.full_pool z hLive),Or.inl rfl⟩)⟩
  let i := lab.symm Z
  have hTag : (lab i).val=z := by simp [i,Z]
  have hs (T : Offer) (hT : T∈os) : T∈full := ((native_nonincident_mask_mem _ _ _ _).mp hT).1
  let emb : OfferType os↪OfferType (physicalCompleteOffers n).toList :=
    ⟨fun u=>⟨u.val,by
      have hh := hs u.val (List.mem_toFinset.mp u.property)
      simpa [full,suffixCatalog,liveProposals] using
        (Finset.mem_filter.mp (by simpa [full,suffixCatalog] using hh :
          u.val∈liveProposals (physicalCompleteOffers n) g)).1⟩,
      fun _ _ he=>Subtype.ext (congrArg (fun t : OfferType (physicalCompleteOffers n).toList => t.val) he)⟩
  exact
    { os := os
      init := fun T ht=>c4_suffix_catalog_eligible _ _ T (hs T ht)
      m := Fintype.card (OfferType os)
      label := lab
      pivot := i
      tag := hTag
      embed := emb.prodMap (Function.Embedding.refl Bool)
      offType := Prod.ext (Subtype.ext hTag) rfl
      graphUnique := H.nodup
      rosterUnique := (Finset.nodup_toList _).filter _
      e := e
      f := f
      partner := native_nonincident_disjoint_partner _ _ _ hFour
      fPivot := hTag.symm ▸ hf
      canonical := fun v hv=>H.canonical v (List.mem_toFinset.mp hv)
      labelBound := H.bounded
      unseen := hTag.symm ▸ hy
      atTarget := hyE
      seedLive := hTag.symm ▸ hSeed
      noOtherInternal := by
        intro T hT hNe
        rw [hTag] at hNe ⊢
        exact ((native_nonincident_mask_mem _ _ _ _).mp hT).2.resolve_left hNe }

end
end JSP960.TrueFourCycle
