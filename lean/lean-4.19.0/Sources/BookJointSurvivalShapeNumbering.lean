module

public import BookJointSurvivalNumericMass
@[expose] public section

/-! A fixed realization of the decoded plane geometry supplies an
enumeration of its physical chains. This numbering is valid for every
clock tape with those same decoded comparisons. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog Timeline
open scoped BigOperators

structure NumberedShape (G : LabelledPlane PhysicalShapeNode) (M : Finset Edge) (os : List Offer) where
  nChain : ℕ
  length : Fin nChain → ℕ
  key : (Σ j, Fin (length j)) ↪ OfferType os
  ontoBan : ∀ T, T ∈ G.shapeBan → ∃ a, (key a).val = T
  iffBan : ∀ T : OfferType os, T.val ∈ G.shapeBan ↔ T ∈ Set.range key
  increasing : ∀ x : OfferType os → ℝ, G.shapeClockOrder M (physicalTapeExtend os x) →
    ∀ j, StrictMono (fun i : Fin (length j) => x (key ⟨j,i⟩))

set_option maxHeartbeats 800000 in
theorem BirthLog.decoded_numeric_numbering {m : ℕ} (L : BirthLog m) (M : Finset Edge)
    (F : LabelledPlane (Edge ⊕ Fin m))
    (hT : ∀ x p, (x,p) ∈ F.entries none ↔
      x ∈ (L.bipartiteRetention M).nodes ∧ L.bipartiteParent x = p)
    (hOrient : ∀ i, L.parent i false ≤ L.parent i true)
    (ty : Fin m → Offer) (hTy : ∀ i, faceVerts (ty i) = L.birthVertices i)
    (os : List Offer) (hTyHost : ∀ i, ty i ∈ os) :
    ∃ q : NumberedShape (F.mapNodes L.visibleShapeNode) M os,
      q.nChain = Fintype.card (L.chainRootType M) ∧
      ∑ j, q.length j = (L.retainedBirths M).card := by
  classical
  let R := L.chainRootType M
  let N := Fintype.card R
  let e : Fin N ≃ R := (Fintype.equivFin R).symm
  let lengths (j : Fin N) := (L.clockChains M ty (e j).val).length
  let S := Equiv.sigmaCongrLeft (β := fun r : R => Fin (L.clockChains M ty r.val).length) e
  let π (a : (Σ j, Fin (lengths j))) := L.increasingPhysicalCoordinate M ty (S a)
  have hHost (k : (Σ j, Fin (lengths j))) : π k ∈ os.toFinset := by
    have hP : π k ∈ Set.range (L.increasingPhysicalCoordinate M ty) := ⟨S k,rfl⟩
    rw [L.increasing_coordinate_range] at hP
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hP
    rw [← he]
    exact List.mem_toFinset.mpr (hTyHost i)
  let f (a : (Σ j, Fin (lengths j))) : OfferType os := ⟨π a,hHost a⟩
  have hInj : Function.Injective f := by
    intro a b hEq
    exact S.injective (L.increasing_coordinate_inj M ty hTy (congrArg Subtype.val hEq))
  let key : (Σ j, Fin (lengths j)) ↪ OfferType os := ⟨f,hInj⟩
  have hBan := L.shapeBan_eq M F hT hOrient ty hTy
  have hOnto (T : Offer) (h : T ∈ (F.mapNodes L.visibleShapeNode).shapeBan) :
      ∃ a, (key a).val = T := by
    rw [hBan] at h
    change T ∈ (↑(L.retainedBirthTypes M ty) : Set Offer) at h
    rw [← L.increasing_coordinate_range] at h
    obtain ⟨k,hk⟩ := h
    exact ⟨S.symm k,by simpa [key,f,π] using hk⟩
  have hIf (T : OfferType os) : T.val ∈ (F.mapNodes L.visibleShapeNode).shapeBan ↔ T ∈ Set.range key := by
    constructor
    · intro h
      obtain ⟨a,ha⟩ := hOnto T.val h
      exact ⟨a,Subtype.ext ha⟩
    · rintro ⟨a,rfl⟩
      rw [hBan]
      change (key a).val ∈ (↑(L.retainedBirthTypes M ty) : Set Offer)
      rw [← L.increasing_coordinate_range]
      exact ⟨S a,rfl⟩
  have hOrd (x : OfferType os → ℝ) (h : (F.mapNodes L.visibleShapeNode).shapeClockOrder M
      (physicalTapeExtend os x)) (j : Fin N) :
      StrictMono (fun i : Fin (lengths j) => x (key ⟨j,i⟩)) := by
    have hh := L.decoded_clock_chambers M F hT hOrient ty hTy (physicalTapeExtend os x) h (e j)
    intro i i' hi
    have hhh := hh hi
    change physicalTapeExtend os x (key ⟨j,i⟩).val <
      physicalTapeExtend os x (key ⟨j,i'⟩).val at hhh
    simpa only [physicalTapeExtend_apply] using hhh
  refine ⟨⟨N,lengths,key,hOnto,hIf,hOrd⟩,rfl,?_⟩
  change (∑ j : Fin N, lengths j) = _
  have hh := Fintype.card_congr S
  rw [Fintype.card_sigma] at hh
  simp only [Fintype.card_fin] at hh
  exact hh.trans (L.clock_coordinate_card M ty hTy)

end JSP960.BookJointSurvival
