module

public import TrueFourCycleLongInjectiveActualShapeCount
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem longInjective_frame_old_size
    {N k : ℕ} {G : Graph} {e : CutEdge G}
    {D : List (OffNativeTrunkStep G (liveProposals (physicalCompleteOffers N) G))}
    (F : LongInjectiveFixedFrame N k G e D) :
    F.old.card≤k+3 := by
  let hw : ∀ t∈liveProposals (physicalCompleteOffers N) G,Eligible G t :=
    fun _ ht=>(mem_filter.mp ht).2
  have hB := longInjective_trunk_births_backward hw D F.pivot e F.trunkChain
  unfold LongInjectiveFixedFrame.old
  rw [hB]
  refine (card_union_le _ _).trans ?_
  rw [faceVerts_card]
  have H := List.toFinset_card_le (longInjectiveTrunkBirths D)
  simp only [longInjectiveTrunkBirths,List.length_map,F.trunkLength] at H ⊢
  omega

/-- A positive fork supplies the literal anchor and both true spoke
vertices. The witnesses do not depend on choosing any whole path. -/
theorem longInjective_frame_actual_coordinates
    {N k : ℕ} {G : Graph} {e : CutEdge G}
    {D : List (OffNativeTrunkStep G (liveProposals (physicalCompleteOffers N) G))}
    (F : LongInjectiveFixedFrame N k G e D) (hS : ∀ f∈G.toFinset,f.1<f.2) :
    ∃ u : GraphVertex G,∃ x z : LongInjectiveNeighbour G u,
      u.val=F.anchor ∧ x.val=F.leftStart ∧ z.val=F.rightStart := by
  let L := edge F.anchor F.leftStart
  let R := edge F.anchor F.rightStart
  have hL : L∈G := longInjective_true_offer_edge_live N G F.birth.val F.birth.property _
    (List.mem_toFinset.mp (mem_erase.mp F.leftChild).2)
  have hR : R∈G := longInjective_true_offer_edge_live N G F.birth.val F.birth.property _
    (List.mem_toFinset.mp (mem_erase.mp F.rightChild).2)
  have hXL : F.leftStart≠F.anchor := by
    intro H
    have h := hS L (List.mem_toFinset.mpr hL)
    simp [L,H,edge] at h
  have hXR : F.rightStart≠F.anchor := by
    intro H
    have h := hS R (List.mem_toFinset.mpr hR)
    simp [R,H,edge] at h
  have hU : F.anchor∈graphEndpoints G := by
    rcases spoke_endpoint F.anchor F.leftStart with H|H
    · change L.1=F.anchor at H
      rw [←H]
      exact mem_union_left _ (mem_image_of_mem _ (List.mem_toFinset.mpr hL))
    · change L.2=F.anchor at H
      rw [←H]
      exact mem_union_right _ (mem_image_of_mem _ (List.mem_toFinset.mpr hL))
  exact ⟨⟨F.anchor,hU⟩,⟨F.leftStart,hXL,hL⟩,⟨F.rightStart,hXR,hR⟩,rfl,rfl,rfl⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
