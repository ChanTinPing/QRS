module

public import BookJointSurvivalCappedPay
@[expose] public section

/-! The cap uses a purely paired weighted simplex. The unexecuted new
vertex is in the prefix support only, not a falsely paid private query. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog Timeline MeasureTheory
open scoped BigOperators ENNReal

set_option maxHeartbeats 950000 in
theorem BirthLog.capped_certificate_local_product {m : ℕ} (L : BirthLog m)
    (M : Finset Edge) (Cmark : ℕ) (hMark : M.card ≤ Cmark)
    (F : LabelledPlane (Edge ⊕ Fin m))
    (hT : ∀ x p, (x,p) ∈ F.entries none ↔
      x ∈ (L.bipartiteRetention M).nodes ∧ L.bipartiteParent x = p)
    (hOrient : ∀ i, L.parent i false ≤ L.parent i true)
    (ty : Fin m → Offer) (hTy : ∀ i, faceVerts (ty i) = L.birthVertices i)
    {g : Graph} {os : List Offer} (N : NumberedShape (F.mapNodes L.visibleShapeNode) M os)
    (hN : ∑ j, N.length j = (L.retainedBirths M).card)
    (B D : ℕ) (t : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (W : Set ℝ) (w : ℝ → ℝ) (floor : ℝ)
    (hf : 0 < floor) (hf1 : floor ≤ 1)
    (hw : ∀ u ∈ W, floor ≤ w u)
    (hPair : ∀ j : {j // j ∈ L.eligiblePairedBirths M},
      ∀ u ∈ W, (replayPrivateMass (g := g) (os := os) (F.mapNodes L.visibleShapeNode) B D
        (L.cappedPairSlot M F hT hOrient j).val u μ).toReal ≤ w u)
    (u : CoreTimeArray N.length) (hu : ∀ j i, u j i ∈ W) :
    let G := F.mapNodes L.visibleShapeNode
    let β := ENNReal.ofReal (floor⁻¹^(4*Cmark))
    (∏ r : {r // r ∈ G.shapeRequests ∅ M}, replayPrivateMass (g := g) (os := os) G B D
      r.val ((clockSlotOfRequest (g := g) N.length N.key G ∅ M N.ontoBan r).cut t u) μ)
      ≤ β * ∏ j, ∏ i, ENNReal.ofReal (w (u j i)) := by
  classical
  intro G β
  let C := Σ j, Fin (N.length j)
  let X := {r // r ∈ G.shapeRequests ∅ M}
  let P := {j // j ∈ L.eligiblePairedBirths M}
  let paid : P ↪ C := ⟨L.numberedPaidSlot M F hT hOrient ty hTy N,
    L.numberedPaidSlot_injective M F hT hOrient ty hTy N⟩
  let f : X → ℝ≥0∞ := fun r =>
    replayPrivateMass (g := g) (os := os) G B D r.val
      ((clockSlotOfRequest (g := g) N.length N.key G ∅ M N.ontoBan r).cut t u) μ
  have hEach : ∀ j : X, f j ≤ 1 := fun j => replayPrivateMass_le_one G B D _ _ μ
  let root : Empty ↪ X := ⟨Empty.elim,by intro e; exact e.elim⟩
  have hDis : Disjoint (Set.range root) (Set.range (L.cappedPairSlot M F hT hOrient)) := by
    apply Set.disjoint_left.mpr
    rintro v ⟨e,_⟩ _
    exact e.elim
  have hLoss : Fintype.card C - Fintype.card P ≤ 4*Cmark := by
    simp only [C,P,Fintype.card_sigma,Fintype.card_fin,Fintype.card_coe,hN]
    have hh := L.eligible_paid_count_for_marks M
    have hCM : 4*M.card ≤ 4*Cmark := Nat.mul_le_mul_left 4 hMark
    change (L.retainedBirths M).card - (L.eligiblePairedBirths M).card ≤ 4*Cmark
    omega
  have hReal := finite_calibrated_slot_product root
    (L.cappedPairSlot M F hT hOrient) paid hDis
    (fun r => (f r).toReal) (fun k => w (u k.1 k.2))
    (fun j => ⟨ENNReal.toReal_nonneg,by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hEach j)⟩)
    (q := 1) zero_le_one le_rfl hf hf1 (fun k => hw _ (hu k.1 k.2))
    (fun e => e.elim)
    (by
      intro p
      have hp := L.static_capped_paired_cut_is_paid M F hT hOrient ty hTy N g t u p
      change
        (replayPrivateMass (g := g) (os := os) G B D
          (L.cappedPairSlot M F hT hOrient p).val
          ((clockSlotOfRequest (g := g) N.length N.key G ∅ M N.ontoBan
            (L.cappedPairSlot M F hT hOrient p)).cut t u) μ).toReal ≤
          w (u (paid p).1 (paid p).2)
      rw [hp]
      exact hPair p _ (hu _ _))
    0 _ (Nat.zero_le _) hLoss
  simp only [pow_zero,one_mul] at hReal
  have hc0 : 0 ≤ floor⁻¹^(4*Cmark) := by positivity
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


set_option maxHeartbeats 1300000 in
theorem BirthLog.actual_capped_certificate_mass_by_pair {m : ℕ} (L : BirthLog m)
    (M : Finset Edge) (Cmark : ℕ) (hMark : M.card ≤ Cmark)
    (F : LabelledPlane (Edge ⊕ Fin m))
    (hT : ∀ x p, (x,p) ∈ F.entries none ↔
      x ∈ (L.bipartiteRetention M).nodes ∧ L.bipartiteParent x = p)
    (hOrient : ∀ i, L.parent i false ≤ L.parent i true)
    (ty : Fin m → Offer) (hTy : ∀ i, faceVerts (ty i) = L.birthVertices i)
    {g : Graph} {os : List Offer} (hTyHost : ∀ i, ty i ∈ os)
    (B D : ℕ) (t : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (W : Set ℝ) (hW : MeasurableSet W)
    (hSupport : ∀ᵐ x : OfferType os → ℝ ∂PriorityClockLaw.clockMeasure μ, ∀ T, x T ∈ W)
    (w : ℝ → ℝ) (hMeas : Measurable w) (floor : ℝ)
    (hf : 0 < floor) (hf1 : floor ≤ 1)
    (hw : ∀ u ∈ W, floor ≤ w u)
    (hPos : (∫⁻ v, ENNReal.ofReal (w v) ∂μ) ≠ 0) (hFin : (∫⁻ v, ENNReal.ofReal (w v) ∂μ) < ⊤)
    (hPair : ∀ j : {j // j ∈ L.eligiblePairedBirths M},
      ∀ u ∈ W, (replayPrivateMass (g := g) (os := os) (F.mapNodes L.visibleShapeNode) B D
        (L.cappedPairSlot M F hT hOrient j).val u μ).toReal ≤ w u) :
    let G := F.mapNodes L.visibleShapeNode
    let b := (L.retainedBirths M).card
    let β := floor⁻¹^(4*Cmark)
    let A := (∫⁻ v, ENNReal.ofReal (w v) ∂μ).toReal
    (PriorityClockLaw.clockMeasure μ {x : OfferType os → ℝ |
      decodedCertificateGood (g := g) (os := os) G ∅ M D B t (physicalTapeExtend os x)}).toReal ≤
      β * (((2*Cmark : ℕ) : ℝ)*A)^b/(b.factorial : ℝ) := by
  intro G b β A
  obtain ⟨N,hCh,hN⟩ := L.decoded_numeric_numbering M F hT hOrient ty hTy os hTyHost
  let Z := ∫⁻ v, ENNReal.ofReal (w v) ∂μ
  have hMass := decoded_certificate_mass_with_fixed_numbering_on N.length N.key G ∅ M
    N.ontoBan N.iffBan B D t μ W hW hSupport (ENNReal.ofReal β)
    (ENNReal.ofReal ∘ w) (ENNReal.measurable_ofReal.comp hMeas) hPos hFin N.increasing
    (fun u _ hu => L.capped_certificate_local_product M Cmark hMark F hT hOrient
      ty hTy N hN B D t μ W w floor hf hf1 hw hPair u hu)
  have hc : N.nChain ≤ 2*Cmark := by
    rw [hCh,Fintype.card_coe]
    exact ((L.asResourceForest.chain_count_le_cutpoints M).trans
      (L.asResourceForest.cutpoints_card_le M)).trans (Nat.mul_le_mul_left 2 hMark)
  have hVolume := ennreal_chain_volumes_le N.length Z hFin.ne b (2*Cmark) hN (by simpa using hc)
  let RHS := (((2*Cmark : ℕ) : ℝ)*A)^b/(b.factorial : ℝ)
  have hBoth := hMass.trans (mul_le_mul_right hVolume _)
  have hNN : 0 ≤ β := by unfold β; positivity
  have hNN' : 0 ≤ RHS := by unfold RHS A; positivity
  rw [← ENNReal.ofReal_mul hNN] at hBoth
  have hR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBoth
  rw [ENNReal.toReal_ofReal (mul_nonneg hNN hNN')] at hR
  simpa [RHS,mul_div_assoc] using hR


end JSP960.BookJointSurvival
