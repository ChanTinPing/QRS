module

public import TrueFourCycleNativeRetainedOldParent
@[expose] public section

/-! Banning the whole enlarged retained old support costs only a
bounded number of incidences per row, even when the retained arms
have polynomial length. The only additional named types outside
the original disabled list are selected ordinary birth triangles. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer} {m : ℕ}

theorem selected_retained_birth_incidence_budget
    (L : BirthLog m) (M : Finset Edge)
    (birthType : Fin m→Offer) (hType : ∀ i,faceVerts (birthType i)=L.birthVertices i)
    (e : Edge) :
    (incidence (L.retainedBirthTypes M birthType) e).card≤2+2*M.card := by
  have hRow := L.retained_birth_incidence_le M birthType hType e
  have hChildren := L.asResourceForest.retained_child_count M e
  have hChain := L.asResourceForest.chain_count_le_cutpoints M
  have hCut := L.asResourceForest.cutpoints_card_le M
  change (children (L.asResourceForest.retain M) L.resourceParent e).card≤_ at hChildren
  omega

set_option maxHeartbeats 2900000 in
theorem enlarged_clean_old_trim_incidence_budget
    (L : BirthLog m) (M : Finset Edge) (hClean : L.extra=∅)
    (birthType : Fin m→Offer) (hType : ∀ i,faceVerts (birthType i)=L.birthVertices i)
    (os : List Offer) (ban : Finset Offer)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆preplantRetainedPairs L (L.retainedBirths M))
    (e : Edge) :
    (incidence (os.toFinset\(trimOffers os ban).toFinset) e).card≤L.seed.card^2+2+2*M.card := by
  classical
  let S := preplantRetainedPairs L (L.retainedBirths M)
  let ret := L.retainedBirthTypes M birthType
  have hO : S⊆L.ordinary := by
    intro f hf
    rcases Finset.mem_union.mp hf with hf|hf
    · exact Finset.mem_union_left _ hf
    · obtain ⟨⟨i,b⟩,_,hF⟩ := Finset.mem_image.mp hf
      exact hF ▸ L.bornEdge_ordinary i b
  have hRow : incidence (os.toFinset\(trimOffers os ban).toFinset) e⊆
      incidence (disabledList L.seed os.toFinset) e ∪ incidence ret e := by
    intro T hT
    obtain ⟨hRm,he⟩ := Finset.mem_filter.mp hT
    obtain ⟨hFull,hGone⟩ := Finset.mem_sdiff.mp hRm
    have hL := List.mem_toFinset.mp hFull
    have hBanT : T∈ban := by
      by_contra hNo
      exact hGone (List.mem_toFinset.mpr ((mem_trim_iff os ban T).mpr ⟨hL,hNo⟩))
    have hS : faceEdges T⊆S := (hBan T hL).mp hBanT
    cases hFlag : enabled L.seed T with
    | false => exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hFull,hFlag⟩,he⟩)
    | true =>
      have hAd : L.asEnrollment.admitted T := ⟨
        fun f hf=>Finset.mem_union_left _ (hO (hS hf)),hFlag⟩
      have hB : L.asEnrollment.birthFace T := by
        by_contra hNo
        obtain ⟨f,_,hF⟩ := exceptional_has_extra hAd hNo
        change f∈L.extra at hF
        rw [hClean] at hF
        simp at hF
      obtain ⟨i,hi⟩ := L.birthFace_index hB
      have hTB : faceEdges T={edge (L.parent i false) (L.parent i true),
        L.bornEdge i false,L.bornEdge i true} := L.birthFace_edges i hi
      have hSp : L.bornEdge i false∈S := hS (by simp [hTB])
      rcases Finset.mem_union.mp hSp with hSeed|hNew
      · exact (L.bornEdge_not_seed i false hSeed).elim
      · obtain ⟨⟨j,b⟩,hj,hE⟩ := Finset.mem_image.mp hNew
        change L.bornEdge j b=L.bornEdge i false at hE
        have hP : (j,b)=(i,false) := L.birth_code_injective hE
        have hji : j=i := congrArg Prod.fst hP
        have hI : i∈L.retainedBirths M := hji ▸ (Finset.mem_product.mp hj).1
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨i,hI,offer_eq_of_verts_eq ((hType i).trans hi.symm)⟩,he⟩)
  have hCount := (Finset.card_le_card hRow).trans (Finset.card_union_le _ _)
  have hDisabled := disabled_incidence_le L.seed os.toFinset e
  have hRet := selected_retained_birth_incidence_budget L M birthType hType e
  change (incidence ret e).card≤_ at hRet
  omega

end
end JSP960.TrueFourCycle

