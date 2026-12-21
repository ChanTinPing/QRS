module

public import TrueFourCycleMixedNumbering
public import BookJointSurvivalCappedPay
public import BookPrivateCavityUnitSupport
@[expose] public section

/-! Fully calibrated mass of a fixed mixed certificate. We may drop
initial singleton tests entirely. A bounded number of unpaid marked
ends retain their clock coordinates but are absorbed only into the
explicit final-volume floor, not into the factorial. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathEnvelope
open JSP960.BookSingleSurvival.OffPathTiming JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem selectedPairOffer_mem_ban {G : LabelledPlane PhysicalShapeNode}
    {seed M : Finset Edge} (q : selectedPairedShapeRequests G seed M) :
    selectedPairOffer q ∈ G.shapeBan := by
  have h0 := q.property
  obtain ⟨s,t,he⟩ := h0.2
  have hp : Sum.inr (s,t) ∈ G.shapeRequests seed M := he ▸ h0.1
  have hx := shapeRequest_cutoff_member G seed M (s,t) hp
  unfold selectedPairOffer
  rw [he]
  exact hx

def mixedPaidSlot {G : LabelledPlane PhysicalShapeNode} {seed M : Finset Edge}
    {os : List Offer} {J W : ℕ} {job : Offer → Fin J} {replica : Fin J → Offer → Fin W}
    (N : NumberedMixedShape G M os job replica) (q : selectedPairedShapeRequests G seed M) :
    (Σ j, Fin (N.length j)) :=
  Classical.choose (N.ontoBan _ (selectedPairOffer_mem_ban q))

theorem mixedPaidSlot_physical {G : LabelledPlane PhysicalShapeNode} {seed M : Finset Edge}
    {os : List Offer} {J W : ℕ} {job : Offer → Fin J} {replica : Fin J → Offer → Fin W}
    (N : NumberedMixedShape G M os job replica) (q : selectedPairedShapeRequests G seed M) :
    (N.key (mixedPaidSlot N q)).1.val = selectedPairOffer q :=
  Classical.choose_spec (N.ontoBan _ (selectedPairOffer_mem_ban q))

def mixedPairSlot {m : ℕ} (L : BirthLog m) (M : Finset Edge)
    (F : LabelledPlane (Edge ⊕ Fin m))
    (hF : ∀ x p, (x,p) ∈ F.entries none ↔
      x ∈ (L.bipartiteRetention M).nodes ∧ L.bipartiteParent x = p)
    (hOrient : ∀ i, L.parent i false ≤ L.parent i true) :
    {j // j ∈ L.eligiblePairedBirths M} ↪
      selectedPairedShapeRequests (F.mapNodes L.visibleShapeNode) L.seed M := by
  let Q := L.decodedPairSlot M F hF hOrient
  refine ⟨fun j => ⟨(Q j).val,(Q j).property,?_⟩,?_⟩
  · exact ⟨_,_,rfl⟩
  · intro j k he
    exact Q.injective (Subtype.ext (congrArg (fun q : selectedPairedShapeRequests
      (F.mapNodes L.visibleShapeNode) L.seed M => q.val) he))

set_option maxHeartbeats 2000000 in
theorem mixed_pair_product_on_window
    {m J W : ℕ} (L : BirthLog m) (M : Finset Edge)
    (F : LabelledPlane (Edge ⊕ Fin m))
    (hF : ∀ x p, (x,p) ∈ F.entries none ↔
      x ∈ (L.bipartiteRetention M).nodes ∧ L.bipartiteParent x = p)
    (hOrient : ∀ i, L.parent i false ≤ L.parent i true)
    (ty : Fin m → Offer) (hTy : ∀ i, faceVerts (ty i) = L.birthVertices i)
    {g : Graph} {os : List Offer} (B D : ℕ) {job : Offer → Fin J} {replica : Fin J → Offer → Fin W}
    (N : NumberedMixedShape (F.mapNodes L.visibleShapeNode) M os job replica)
    (hN : ∑ j, N.length j = (L.retainedBirths M).card)
    (window : Set ℝ) (w : ℝ → ℝ) {floor : ℝ}
    (hf : 0 < floor) (hf1 : floor ≤ 1) (hw : ∀ t ∈ window, floor ≤ w t)
    (hPair : ∀ j : {j // j ∈ L.eligiblePairedBirths M}, ∀ t ∈ window,
      (replayPrivateMass (g := g) (os := os) (F.mapNodes L.visibleShapeNode) B D
        (L.decodedPairSlot M F hF hOrient j).val t clockMeasure).toReal ≤ w t)
    (u : CoreTimeArray N.length) (hu : ∀ j i, u j i ∈ window) :
    (∏ q : selectedPairedShapeRequests (F.mapNodes L.visibleShapeNode) L.seed M,
      replayPrivateMass (g := g) (os := os) (F.mapNodes L.visibleShapeNode) B D q.val
        (u (mixedPaidSlot N q).1 (mixedPaidSlot N q).2) clockMeasure)
      ≤ ENNReal.ofReal (floor⁻¹^(4*M.card)) * ∏ j, ∏ i, ENNReal.ofReal (w (u j i)) := by
  classical
  let G := F.mapNodes L.visibleShapeNode
  let S := selectedPairedShapeRequests G L.seed M
  let C := Σ j, Fin (N.length j)
  let P := {j // j ∈ L.eligiblePairedBirths M}
  let s : P ↪ S := mixedPairSlot L M F hF hOrient
  let funCut (q : S) := mixedPaidSlot N q
  let cost (q : S) := replayPrivateMass (g := g) (os := os) G B D q.val
    (u (funCut q).1 (funCut q).2) clockMeasure
  let wr (c : C) := w (u c.1 c.2)
  have hp (p : P) : (N.key (funCut (s p))).1.val = ty (L.choosePaidTarget M p).child :=
    (mixedPaidSlot_physical N (s p)).trans
      (L.shapeBorn_offer_eq ty hTy hOrient (L.choosePaidTarget M p).child)
  let paid : P ↪ C := ⟨fun p => funCut (s p),fun j k h => by
    apply Subtype.ext
    apply L.paid_child_separates_parents M (L.choosePaidTarget M j) (L.choosePaidTarget M k)
    apply L.birthType_injective ty hTy
    rw [← hp j,← hp k]
    exact congrArg (fun q : C => (N.key q).1.val) h⟩
  let emptySlot : Empty ↪ S := ⟨Empty.elim,fun e _ _ => e.elim⟩
  have hLoss : Fintype.card C - Fintype.card P ≤ 4*M.card := by
    simp only [C,P,Fintype.card_sigma,Fintype.card_fin,Fintype.card_coe,hN]
    have hh := L.eligible_paid_count_for_marks M
    omega
  have hOne (q : S) : cost q ≤ 1 :=
    replayPrivateMass_le_one G B D _ _ clockMeasure
  have hReal := finite_calibrated_slot_product emptySlot s paid
    (Set.disjoint_left.mpr (by rintro _ ⟨e,_,_⟩; exact e.elim))
    (fun q => (cost q).toReal) wr (q := 1) (floor := floor)
    (fun q => ⟨ENNReal.toReal_nonneg,by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hOne q)⟩)
    zero_le_one le_rfl hf hf1 (fun q => hw _ (hu q.1 q.2))
    (fun e => e.elim) (fun p => hPair p _ (hu (paid p).1 (paid p).2))
    0 (4*M.card) (Nat.zero_le _) hLoss
  have hC : 0 ≤ floor⁻¹^(4*M.card) := by positivity
  have hw0 (a : C) : 0 ≤ wr a := hf.le.trans (hw _ (hu a.1 a.2))
  have hE := ENNReal.ofReal_le_ofReal hReal
  rw [one_pow,one_mul,ENNReal.ofReal_mul hC,ENNReal.ofReal_prod_of_nonneg (fun a _ => hw0 a),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)] at hE
  have hProd : (∏ q : S, ENNReal.ofReal (cost q).toReal) = ∏ q : S, cost q :=
    Finset.prod_congr rfl (fun q _ =>
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hOne q)))
  rw [hProd,Fintype.prod_sigma' (fun (j : Fin N.nChain) (i : Fin (N.length j)) =>
    ENNReal.ofReal (w (u j i)))] at hE
  exact hE

end
end JSP960.TrueFourCycle

