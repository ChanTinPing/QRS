module

public import BookJointSurvivalCappedCover
@[expose] public section

/-! Exact charged cutoff indices and row budgets for an enlarged marked
pre-crossing core. There is no survival charge at the prescribed book
roots of this discarded branch. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog Timeline
open scoped BigOperators

noncomputable def BirthLog.cappedPairSlot {m : ℕ} (L : BirthLog m) (M : Finset Edge)
    (F : LabelledPlane (Edge ⊕ Fin m))
    (hT : ∀ x p, (x,p) ∈ F.entries none ↔
      x ∈ (L.bipartiteRetention M).nodes ∧ L.bipartiteParent x = p)
    (hOrient : ∀ i, L.parent i false ≤ L.parent i true) :
    {j // j ∈ L.eligiblePairedBirths M} ↪
      {q // q ∈ (F.mapNodes L.visibleShapeNode).shapeRequests ∅ M} := by
  classical
  refine ⟨fun j => ⟨(L.decodedPairSlot M F hT hOrient j).val,?_⟩,?_⟩
  · have hj := (L.decodedPairSlot M F hT hOrient j).property
    have he : (L.decodedPairSlot M F hT hOrient j).val = Sum.inr
        ((L.label j.val,L.pivot j.val),
          (L.label (L.choosePaidTarget M j).child,L.pivot (L.choosePaidTarget M j).child)) := rfl
    rw [he] at hj ⊢
    simpa [LabelledPlane.shapeRequests] using hj
  · intro j k hj
    have he := congrArg (fun z : {q // q ∈ (F.mapNodes L.visibleShapeNode).shapeRequests ∅ M} => z.val) hj
    exact (L.decodedPairSlot M F hT hOrient).injective (Subtype.ext he)

theorem BirthLog.static_capped_paired_cut_is_paid {m : ℕ} (L : BirthLog m) (M : Finset Edge)
    (F : LabelledPlane (Edge ⊕ Fin m))
    (hT : ∀ x p, (x,p) ∈ F.entries none ↔
      x ∈ (L.bipartiteRetention M).nodes ∧ L.bipartiteParent x = p)
    (hOrient : ∀ i, L.parent i false ≤ L.parent i true)
    (ty : Fin m → Offer) (hTy : ∀ i, faceVerts (ty i) = L.birthVertices i)
    {os : List Offer} (N : NumberedShape (F.mapNodes L.visibleShapeNode) M os)
    (g : Graph) (t : ℝ) (u : CoreTimeArray N.length)
    (j : {j // j ∈ L.eligiblePairedBirths M}) :
    let G := F.mapNodes L.visibleShapeNode
    let k := L.numberedPaidSlot M F hT hOrient ty hTy N j
    (clockSlotOfRequest (g := g) N.length N.key G ∅ M N.ontoBan
      (L.cappedPairSlot M F hT hOrient j)).cut t u = u k.1 k.2 := by
  intro G k
  let i := (L.choosePaidTarget M j).child
  let p := ((L.label j.val,L.pivot j.val),(L.label i,L.pivot i))
  have hp : Sum.inr p ∈ G.shapeRequests ∅ M := (L.cappedPairSlot M F hT hOrient j).property
  let a := Classical.choose (N.ontoBan _ (shapeRequest_cutoff_member G ∅ M p hp))
  have ha : (N.key a).val = shapeBirthOffer p.2 :=
    Classical.choose_spec (N.ontoBan _ (shapeRequest_cutoff_member G ∅ M p hp))
  have hk := L.numberedPaidSlot_spec M F hT hOrient ty hTy N j
  have hEq : a = k := N.key.injective (Subtype.ext
    ((ha.trans (L.shapeBorn_offer_eq ty hTy hOrient i)).trans hk.symm))
  change u a.1 a.2 = u k.1 k.2
  rw [hEq]


theorem BirthLog.eligible_paid_count_for_marks {m : ℕ} (L : BirthLog m) (M : Finset Edge) :
    (L.retainedBirths M).card - 4*M.card ≤ (L.eligiblePairedBirths M).card := by
  classical
  have hCover : L.retainedBirths M ⊆ L.eligiblePairedBirths M ∪ (L.cutBirths M ∪ L.retainedTwins M) := by
    intro i hi
    by_cases hC : i ∈ L.cutBirths M
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ hC)
    by_cases hT : i ∈ L.retainedTwins M
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ hT)
    · exact Finset.mem_union_left _ (L.noncut_nontwin_retained_eligible M hi hC hT)
  have hD := (Finset.card_le_card hCover).trans (Finset.card_union_le ..)
  have hB := Finset.card_union_le (L.cutBirths M) (L.retainedTwins M)
  have hC := (L.cutBirths_card M).trans (L.asResourceForest.cutpoints_card_le M)
  have hCh := (L.asResourceForest.chain_count_le_cutpoints M).trans
    (L.asResourceForest.cutpoints_card_le M)
  have hE := (L.twins_paid_by_chains M).trans hCh
  omega

theorem BirthLog.banned_incidence_for_marks {m : ℕ} (L : BirthLog m) (M : Finset Edge)
    (ty : Fin m → Offer) (hTy : ∀ i, faceVerts (ty i) = L.birthVertices i) (e : Edge) :
    (incidence (L.retainedBirthTypes M ty) e).card ≤ 2+2*M.card := by
  have h1 := L.retained_birth_incidence_le M ty hTy e
  have h2 := L.asResourceForest.retained_child_count M e
  have h3 := (L.asResourceForest.chain_count_le_cutpoints M).trans (L.asResourceForest.cutpoints_card_le M)
  change (children (L.asResourceForest.retain M) L.resourceParent e).card ≤ _ at h2
  omega

end JSP960.BookJointSurvival
