module

public import BookJointSurvivalLocalCalibration
@[expose] public section

/-! Actual decoded certificate mass, with the local surviving-root and
paired-pivot probabilities as the only conditional inputs. The final
bound already has the exponential-series factorial used in the ledger. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog Timeline MeasureTheory
open scoped BigOperators ENNReal

theorem ennreal_chain_volumes_le {I : Type*} [Fintype I] (l : I → ℕ)
    (z : ℝ≥0∞) (hz : z ≠ ⊤) (n B : ℕ)
    (hn : ∑ j, l j = n) (hB : Fintype.card I ≤ B) :
    (∏ j, z^(l j) * ((l j).factorial : ℝ≥0∞)⁻¹) ≤
      ENNReal.ofReal (((B : ℝ)*z.toReal)^n/(n.factorial : ℝ)) := by
  classical
  have hEach (j : I) : ENNReal.ofReal (z.toReal^(l j)/( (l j).factorial : ℝ)) =
      z^(l j) * ((l j).factorial : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.factorial_pos (l j)),
      ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hz,ENNReal.ofReal_natCast,div_eq_mul_inv]
  have hProd := product_chain_volumes_le (Finset.univ : Finset I) l
    (a := z.toReal) ENNReal.toReal_nonneg
  simp only [Finset.card_univ,hn] at hProd
  have hCard : (Fintype.card I : ℝ) ≤ B := by exact_mod_cast hB
  have hNum : ((Fintype.card I : ℝ)*z.toReal)^n ≤ ((B : ℝ)*z.toReal)^n :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hCard ENNReal.toReal_nonneg) _
  have hUpper := ENNReal.ofReal_le_ofReal (hProd.trans (div_le_div_of_nonneg_right hNum (by positivity)))
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)] at hUpper
  simpa only [hEach] using hUpper

set_option maxHeartbeats 1300000 in
theorem BirthLog.actual_decoded_certificate_mass_by_seed_pair {m : ℕ} (L : BirthLog m)
    (offers : Finset Offer) (a : ℕ) (hSparse : ∀ U, (within U L.seed).card ≤ a*U.card)
    (F : LabelledPlane (Edge ⊕ Fin m))
    (hT : ∀ x p, (x,p) ∈ F.entries none ↔
      x ∈ (L.bipartiteRetention (L.repairMarks offers)).nodes ∧ L.bipartiteParent x = p)
    (hOrient : ∀ i, L.parent i false ≤ L.parent i true)
    (ty : Fin m → Offer) (hTy : ∀ i, faceVerts (ty i) = L.birthVertices i)
    {g : Graph} {os : List Offer} (hTyHost : ∀ i, ty i ∈ os)
    (B D : ℕ) (t : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (W : Set ℝ) (hW : MeasurableSet W)
    (hSupport : ∀ᵐ x : OfferType os → ℝ ∂PriorityClockLaw.clockMeasure μ, ∀ T, x T ∈ W)
    (w : ℝ → ℝ) (hMeas : Measurable w) (q floor : ℝ)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hf : 0 < floor) (hf1 : floor ≤ 1)
    (hw : ∀ u ∈ W, floor ≤ w u)
    (hPos : (∫⁻ v, ENNReal.ofReal (w v) ∂μ) ≠ 0) (hFin : (∫⁻ v, ENNReal.ofReal (w v) ∂μ) < ⊤)
    (hSingle : ∀ e ∈ L.seed \ L.asResourceForest.retain (L.repairMarks offers),
      (replayPrivateMass (g := g) (os := os) (F.mapNodes L.visibleShapeNode) B D (.inl e) t μ).toReal ≤ q)
    (hPair : ∀ j : {j // j ∈ L.eligiblePairedBirths (L.repairMarks offers)},
      ∀ u ∈ W, (replayPrivateMass (g := g) (os := os) (F.mapNodes L.visibleShapeNode) B D
        (L.decodedPairSlot (L.repairMarks offers) F hT hOrient j).val u μ).toReal ≤ w u) :
    let G := F.mapNodes L.visibleShapeNode
    let M := L.repairMarks offers
    let b := (L.retainedBirths M).card
    let j := L.extra.card
    let β := (q^(L.seed.card - (2*a+12)*j) * floor⁻¹^((8*a+48)*j))
    let A := (∫⁻ v, ENNReal.ofReal (w v) ∂μ).toReal
    (PriorityClockLaw.clockMeasure μ {x : OfferType os → ℝ |
      decodedCertificateGood (g := g) (os := os) G L.seed M D B t (physicalTapeExtend os x)}).toReal ≤
      β * ((((4*a+24)*j : ℕ) : ℝ)*A)^b/(b.factorial : ℝ) := by
  intro G M b j β A
  obtain ⟨N,hCh,hN⟩ := L.decoded_numeric_numbering M F hT hOrient ty hTy os hTyHost
  let Z := ∫⁻ v, ENNReal.ofReal (w v) ∂μ
  have hMass := decoded_certificate_mass_with_fixed_numbering_on N.length N.key G L.seed M
    N.ontoBan N.iffBan B D t μ W hW hSupport (ENNReal.ofReal β)
    (ENNReal.ofReal ∘ w) (ENNReal.measurable_ofReal.comp hMeas) hPos hFin N.increasing
    (fun u _ hu => L.decoded_certificate_local_product offers a hSparse F hT hOrient
      ty hTy N hN B D t μ W w q floor hq hq1 hf hf1 hw hSingle hPair u hu)
  have hc : N.nChain ≤ (4*a+24)*j := by
    rw [hCh,Fintype.card_coe]
    exact L.actual_repair_chain_count offers a hSparse
  have hVolume := ennreal_chain_volumes_le N.length Z hFin.ne b ((4*a+24)*j) hN (by simpa using hc)
  let RHS := ((((4*a+24)*j : ℕ) : ℝ)*A)^b/(b.factorial : ℝ)
  have hBoth := hMass.trans (mul_le_mul_right hVolume _)
  have hNN : 0 ≤ β := by unfold β; positivity
  have hNN' : 0 ≤ RHS := by unfold RHS A; positivity
  rw [← ENNReal.ofReal_mul hNN] at hBoth
  have hR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBoth
  rw [ENNReal.toReal_ofReal (mul_nonneg hNN hNN')] at hR
  simpa [RHS,mul_div_assoc] using hR

end JSP960.BookJointSurvival
