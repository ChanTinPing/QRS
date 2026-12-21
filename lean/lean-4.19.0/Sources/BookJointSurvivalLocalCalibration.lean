module

public import BookJointSurvivalWindowMass
@[expose] public section

/-! Complete the deterministic relative product for the genuine decoded
certificate. The only probability inputs here are local private single
and two-spoke calibration on the actual trimmed catalogue. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog Timeline MeasureTheory
open scoped BigOperators ENNReal

noncomputable def replayPrivateMass {g : Graph} {os : List Offer}
    (G : LabelledPlane PhysicalShapeNode) (B D : ℕ) (q : ShapeAssayRequest)
    (cut : ℝ) (μ : Measure ℝ) : ℝ≥0∞ :=
  PriorityClockLaw.clockMeasure μ {x : Address Unit g (trimOffers os G.shapeBan) B → ℝ |
    ((shapeReplayScanner G B D cut q).run x).2 = true}

theorem replayPrivateMass_le_one {g : Graph} {os : List Offer}
    (G : LabelledPlane PhysicalShapeNode) (B D : ℕ) (q : ShapeAssayRequest)
    (cut : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    replayPrivateMass (g := g) (os := os) G B D q cut μ ≤ 1 := by
  unfold replayPrivateMass PriorityClockLaw.clockMeasure
  calc
    _ ≤ (Measure.pi (fun _ : Address Unit g (trimOffers os G.shapeBan) B => μ)) Set.univ :=
      measure_mono (Set.subset_univ _)
    _ = 1 := measure_univ

set_option maxHeartbeats 950000 in
theorem BirthLog.decoded_certificate_local_product {m : ℕ} (L : BirthLog m)
    (offers : Finset Offer) (a : ℕ) (hSparse : ∀ U, (within U L.seed).card ≤ a*U.card)
    (F : LabelledPlane (Edge ⊕ Fin m))
    (hT : ∀ x p, (x,p) ∈ F.entries none ↔
      x ∈ (L.bipartiteRetention (L.repairMarks offers)).nodes ∧ L.bipartiteParent x = p)
    (hOrient : ∀ i, L.parent i false ≤ L.parent i true)
    (ty : Fin m → Offer) (hTy : ∀ i, faceVerts (ty i) = L.birthVertices i)
    {g : Graph} {os : List Offer} (N : NumberedShape (F.mapNodes L.visibleShapeNode) (L.repairMarks offers) os)
    (hN : ∑ j, N.length j = (L.retainedBirths (L.repairMarks offers)).card)
    (B D : ℕ) (t : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (W : Set ℝ) (w : ℝ → ℝ) (q floor : ℝ)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hf : 0 < floor) (hf1 : floor ≤ 1)
    (hw : ∀ u ∈ W, floor ≤ w u)
    (hSingle : ∀ e ∈ L.seed \ L.asResourceForest.retain (L.repairMarks offers),
      (replayPrivateMass (g := g) (os := os) (F.mapNodes L.visibleShapeNode) B D (.inl e) t μ).toReal ≤ q)
    (hPair : ∀ j : {j // j ∈ L.eligiblePairedBirths (L.repairMarks offers)},
      ∀ u ∈ W, (replayPrivateMass (g := g) (os := os) (F.mapNodes L.visibleShapeNode) B D
        (L.decodedPairSlot (L.repairMarks offers) F hT hOrient j).val u μ).toReal ≤ w u)
    (u : CoreTimeArray N.length) (hu : ∀ j i, u j i ∈ W) :
    let G := F.mapNodes L.visibleShapeNode
    let M := L.repairMarks offers
    let β := ENNReal.ofReal (q^(L.seed.card - (2*a+12)*L.extra.card) *
      floor⁻¹^((8*a+48)*L.extra.card))
    (∏ r : {r // r ∈ G.shapeRequests L.seed M}, replayPrivateMass (g := g) (os := os) G B D
      r.val ((clockSlotOfRequest (g := g) N.length N.key G L.seed M N.ontoBan r).cut t u) μ)
      ≤ β * ∏ j, ∏ i, ENNReal.ofReal (w (u j i)) := by
  classical
  intro G M β
  let C := Σ j, Fin (N.length j)
  let X := {r // r ∈ G.shapeRequests L.seed M}
  let R := {e // e ∈ L.seed \ L.asResourceForest.retain M}
  let P := {j // j ∈ L.eligiblePairedBirths M}
  let paid : P ↪ C := ⟨L.numberedPaidSlot M F hT hOrient ty hTy N,
    L.numberedPaidSlot_injective M F hT hOrient ty hTy N⟩
  let f : X → ℝ≥0∞ := fun r =>
    replayPrivateMass (g := g) (os := os) G B D r.val
      ((clockSlotOfRequest (g := g) N.length N.key G L.seed M N.ontoBan r).cut t u) μ
  have hEach : ∀ j : X, f j ≤ 1 := fun j => replayPrivateMass_le_one G B D _ _ μ
  have hR : L.seed.card-(2*a+12)*L.extra.card ≤ Fintype.card R := by
    rw [Fintype.card_coe]
    exact L.untouched_seed_count offers a hSparse
  have hLoss : Fintype.card C - Fintype.card P ≤ (8*a+48)*L.extra.card := by
    simp only [C,P,Fintype.card_sigma,Fintype.card_fin,Fintype.card_coe,hN]
    have hh := L.eligible_paid_count offers a hSparse
    change (L.retainedBirths M).card - (8*a+48)*L.extra.card ≤ (L.eligiblePairedBirths M).card at hh
    change (L.retainedBirths M).card - (L.eligiblePairedBirths M).card ≤ (8*a+48)*L.extra.card
    omega
  have hReal := finite_calibrated_slot_product (L.decodedRootSlot M F hT)
    (L.decodedPairSlot M F hT hOrient) paid (L.decoded_slots_disjoint M F hT hOrient)
    (fun r => (f r).toReal) (fun k => w (u k.1 k.2))
    (fun j => ⟨ENNReal.toReal_nonneg,by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hEach j)⟩)
    hq hq1 hf hf1 (fun k => hw _ (hu k.1 k.2))
    (fun e => hSingle e.val e.property)
    (by
      intro p
      have hp := L.static_paired_cut_is_paid M F hT hOrient ty hTy N g t u p
      change
        (replayPrivateMass (g := g) (os := os) G B D
          (L.decodedPairSlot M F hT hOrient p).val
          ((clockSlotOfRequest (g := g) N.length N.key G L.seed M N.ontoBan
            (L.decodedPairSlot M F hT hOrient p)).cut t u) μ).toReal ≤
          w (u (paid p).1 (paid p).2)
      rw [hp]
      exact hPair p _ (hu _ _))
    _ _ hR hLoss
  have hc0 : 0 ≤ q^(L.seed.card - (2*a+12)*L.extra.card) * floor⁻¹^((8*a+48)*L.extra.card) := by positivity
  have hW0 : ∀ k : C, 0 ≤ w (u k.1 k.2) := fun k => hf.le.trans (hw _ (hu k.1 k.2))
  have ht (j : X) : f j ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hEach j)
  have hE := ENNReal.ofReal_le_ofReal hReal
  change (∏ j : X, f j) ≤ _
  rw [ENNReal.ofReal_mul hc0,ENNReal.ofReal_prod_of_nonneg (fun k _ => hW0 k),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)] at hE
  have hProd : (∏ i : X, ENNReal.ofReal (f i).toReal) = (∏ i : X, f i) :=
    Finset.prod_congr rfl (fun i _ => ENNReal.ofReal_toReal (ht i))
  rw [hProd,Fintype.prod_sigma' (fun (j : Fin N.nChain) (i : Fin (N.length j)) =>
    ENNReal.ofReal (w (u j i)))] at hE
  exact hE

end JSP960.BookJointSurvival
