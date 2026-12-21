module

public import BookJointSurvivalCalibratedProduct
@[expose] public section

/-! The selected child of each true pair request is exactly the coordinate
read by its finite static cutoff. The transfer is insensitive to which
fixed realization supplied the chain-coordinate numbering. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog Timeline
open scoped BigOperators
noncomputable local instance : DecidableEq Offer := Classical.decEq _

noncomputable def BirthLog.numberedPaidSlot {m : ℕ} (L : BirthLog m) (M : Finset Edge)
    (F : LabelledPlane (Edge ⊕ Fin m))
    (hT : ∀ x p, (x,p) ∈ F.entries none ↔
      x ∈ (L.bipartiteRetention M).nodes ∧ L.bipartiteParent x = p)
    (hOrient : ∀ i, L.parent i false ≤ L.parent i true)
    (ty : Fin m → Offer) (hTy : ∀ i, faceVerts (ty i) = L.birthVertices i)
    {os : List Offer} (N : NumberedShape (F.mapNodes L.visibleShapeNode) M os)
    (j : {j // j ∈ L.eligiblePairedBirths M}) : (Σ k, Fin (N.length k)) :=
  Classical.choose (N.ontoBan (ty (L.choosePaidTarget M j).child)
    ((L.shapeBan_eq M F hT hOrient ty hTy).symm ▸
      Finset.mem_image.mpr ⟨(L.choosePaidTarget M j).child,(L.choosePaidTarget M j).child_retained,rfl⟩))

theorem BirthLog.numberedPaidSlot_spec {m : ℕ} (L : BirthLog m) (M : Finset Edge)
    (F : LabelledPlane (Edge ⊕ Fin m))
    (hT : ∀ x p, (x,p) ∈ F.entries none ↔
      x ∈ (L.bipartiteRetention M).nodes ∧ L.bipartiteParent x = p)
    (hOrient : ∀ i, L.parent i false ≤ L.parent i true)
    (ty : Fin m → Offer) (hTy : ∀ i, faceVerts (ty i) = L.birthVertices i)
    {os : List Offer} (N : NumberedShape (F.mapNodes L.visibleShapeNode) M os)
    (j : {j // j ∈ L.eligiblePairedBirths M}) :
    (N.key (L.numberedPaidSlot M F hT hOrient ty hTy N j)).val =
      ty (L.choosePaidTarget M j).child :=
  Classical.choose_spec (N.ontoBan (ty (L.choosePaidTarget M j).child)
    ((L.shapeBan_eq M F hT hOrient ty hTy).symm ▸
      Finset.mem_image.mpr ⟨(L.choosePaidTarget M j).child,(L.choosePaidTarget M j).child_retained,rfl⟩))

theorem BirthLog.numberedPaidSlot_injective {m : ℕ} (L : BirthLog m) (M : Finset Edge)
    (F : LabelledPlane (Edge ⊕ Fin m))
    (hT : ∀ x p, (x,p) ∈ F.entries none ↔
      x ∈ (L.bipartiteRetention M).nodes ∧ L.bipartiteParent x = p)
    (hOrient : ∀ i, L.parent i false ≤ L.parent i true)
    (ty : Fin m → Offer) (hTy : ∀ i, faceVerts (ty i) = L.birthVertices i)
    {os : List Offer} (N : NumberedShape (F.mapNodes L.visibleShapeNode) M os) :
    Function.Injective (L.numberedPaidSlot M F hT hOrient ty hTy N) := by
  intro j k h
  apply Subtype.ext
  apply L.paid_child_separates_parents M (L.choosePaidTarget M j) (L.choosePaidTarget M k)
  apply L.birthType_injective ty hTy
  rw [← L.numberedPaidSlot_spec M F hT hOrient ty hTy N j,
    ← L.numberedPaidSlot_spec M F hT hOrient ty hTy N k,h]

theorem BirthLog.static_paired_cut_is_paid {m : ℕ} (L : BirthLog m) (M : Finset Edge)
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
    (clockSlotOfRequest (g := g) N.length N.key G L.seed M N.ontoBan
      (L.decodedPairSlot M F hT hOrient j)).cut t u = u k.1 k.2 := by
  intro G k
  let i := (L.choosePaidTarget M j).child
  let p := ((L.label j.val,L.pivot j.val),(L.label i,L.pivot i))
  have hp : Sum.inr p ∈ G.shapeRequests L.seed M := (L.decodedPairSlot M F hT hOrient j).property
  let a := Classical.choose (N.ontoBan _ (shapeRequest_cutoff_member G L.seed M p hp))
  have ha : (N.key a).val = shapeBirthOffer p.2 :=
    Classical.choose_spec (N.ontoBan _ (shapeRequest_cutoff_member G L.seed M p hp))
  have hk := L.numberedPaidSlot_spec M F hT hOrient ty hTy N j
  have hEq : a = k := N.key.injective (Subtype.ext
    ((ha.trans (L.shapeBorn_offer_eq ty hTy hOrient i)).trans hk.symm))
  change u a.1 a.2 = u k.1 k.2
  rw [hEq]

theorem BirthLog.static_seed_cut_terminal {m : ℕ} (L : BirthLog m) (M : Finset Edge)
    (F : LabelledPlane (Edge ⊕ Fin m))
    (hT : ∀ x p, (x,p) ∈ F.entries none ↔
      x ∈ (L.bipartiteRetention M).nodes ∧ L.bipartiteParent x = p)
    {os : List Offer} (N : NumberedShape (F.mapNodes L.visibleShapeNode) M os)
    (g : Graph) (t : ℝ) (u : CoreTimeArray N.length)
    (e : {e // e ∈ L.seed \ L.asResourceForest.retain M}) :
    (clockSlotOfRequest (g := g) N.length N.key (F.mapNodes L.visibleShapeNode) L.seed M N.ontoBan
      (L.decodedRootSlot M F hT e)).cut t u = t := rfl

end JSP960.BookJointSurvival
