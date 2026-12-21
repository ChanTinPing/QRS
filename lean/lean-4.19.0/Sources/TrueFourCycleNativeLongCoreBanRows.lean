module

public import TrueFourCycleNativeEnlargedBanIncidences
@[expose] public section

/-! Long named cores also permit the omitted-row scale: charge
the actual original core's incidences, not its total squared
size. Two original core edges in a removed triangle force the
third inside that induced core. -/

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {m : ℕ}

def namedOldCoreTypes (seed : Finset Edge) (os : Finset Offer) : Finset Offer := by
  classical exact os.filter (fun t=>faceEdges t⊆seed)

set_option maxHeartbeats 2900000 in
theorem enlarged_clean_old_trim_incidence_uses_actual_core_rows
    (L : BirthLog m) (M : Finset Edge) (hClean : L.extra=∅)
    (hInduced : within L.initial L.host=L.seed)
    (birthType : Fin m→Offer) (hType : ∀ i,faceVerts (birthType i)=L.birthVertices i)
    (os : List Offer) (ban : Finset Offer)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆preplantRetainedPairs L (L.retainedBirths M))
    (e : Edge) :
    (incidence (os.toFinset\(trimOffers os ban).toFinset) e).card≤(incidence (namedOldCoreTypes L.seed os.toFinset) e).card+2+2*M.card := by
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
      incidence (namedOldCoreTypes L.seed os.toFinset) e ∪ incidence ret e := by
    intro T hT
    obtain ⟨hRm,he⟩ := Finset.mem_filter.mp hT
    obtain ⟨hFull,hGone⟩ := Finset.mem_sdiff.mp hRm
    have hL := List.mem_toFinset.mp hFull
    have hBanT : T∈ban := by
      by_contra hNo
      exact hGone (List.mem_toFinset.mpr ((mem_trim_iff os ban T).mpr ⟨hL,hNo⟩))
    have hS : faceEdges T⊆S := (hBan T hL).mp hBanT
    cases hFlag : enabled L.seed T with
    | false =>
      have hTwo : 2≤(faceEdges T∩L.seed).card := by
        unfold enabled at hFlag
        exact Nat.le_of_not_lt (of_decide_eq_false hFlag)
      obtain ⟨f,hf,j,hj,hne⟩ := Finset.one_lt_card.mp hTwo
      obtain ⟨hfT,hfS⟩ := Finset.mem_inter.mp hf
      obtain ⟨hjT,hjS⟩ := Finset.mem_inter.mp hj
      obtain ⟨_,hf₁,hf₂⟩ := Finset.mem_filter.mp (L.seedWithin hfS)
      obtain ⟨_,hj₁,hj₂⟩ := Finset.mem_filter.mp (L.seedWithin hjS)
      have hVertices := two_focus_resources_enroll_face hfT hjT hne hf₁ hf₂ hj₁ hj₂
      have hIn : faceEdges T⊆L.seed := by
        intro q hq
        have hHost := (Finset.mem_filter.mp (L.ordinaryWithin (hO (hS hq)))).1
        have hEnds := face_edge_endpoints hq
        rw [←hInduced]
        exact Finset.mem_filter.mpr ⟨hHost,hVertices hEnds.1,hVertices hEnds.2⟩
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hFull,hIn⟩,he⟩)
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
  have hRet := selected_retained_birth_incidence_budget L M birthType hType e
  change (incidence ret e).card≤_ at hRet
  omega

end
end JSP960.TrueFourCycle

