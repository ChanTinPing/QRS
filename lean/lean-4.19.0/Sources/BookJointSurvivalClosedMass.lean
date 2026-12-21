module

public import BookJointSurvivalCanonicalCalibration
@[expose] public section

/-! The concrete unit-clock mass after singleton and pair cavity bounds
is exactly the usual logarithmic paid-volume expression. The lower
floor is the true final paired benchmark, not a localized cutoff. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Replay
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathEnvelope
open JSP960.BookSingleSurvival.OffPathTiming JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookPrivateCavity Timeline
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable local instance : DecidableEq Offer := Classical.decEq _

theorem scaled_clock_measure {D eta : ℝ} (hD : 0 < D) :
    (∫⁻ t, ENNReal.ofReal ((1+eta)^2*weight D t) ∂clockMeasure) =
      ENNReal.ofReal ((1+eta)^2*timeBudget D) := by
  simp only [ENNReal.ofReal_mul (sq_nonneg (1+eta))]
  change (∫⁻ t, ENNReal.ofReal ((1+eta)^2)*weightENN D t ∂clockMeasure) = _
  rw [lintegral_const_mul _ (weightENN_measurable D),weighted_clock_mass hD]

set_option maxHeartbeats 1500000 in
theorem BirthLog.actual_completed_mass_calibrated {m : ℕ} (L : BirthLog m)
    (offers : Finset Offer) (a : ℕ) (hSparse : ∀ U, (within U L.seed).card ≤ a*U.card)
    (F : LabelledPlane (Edge ⊕ Fin m))
    (hT : ∀ x p, (x,p) ∈ F.entries none ↔
      x ∈ (L.bipartiteRetention (L.repairMarks offers)).nodes ∧ L.bipartiteParent x = p)
    (hOrient : ∀ i, L.parent i false ≤ L.parent i true)
    (ty : Fin m → Offer) (hTy : ∀ i, faceVerts (ty i) = L.birthVertices i)
    {g : Graph} {os : List Offer} (hHost : L.host = g.toFinset) (hTyHost : ∀ i, ty i ∈ os)
    (B n : ℕ) {D eta : ℝ} (hD : 0 < D) (hEta : 0 ≤ eta) :
    let G := F.mapNodes L.visibleShapeNode
    let M := L.repairMarks offers
    let os' := trimOffers os G.shapeBan
    let b := (L.retainedBirths M).card
    let j := L.extra.card
    let s := (1+eta)*benchmark D 1
    let β := (s^(L.seed.card - (2*a+12)*j) * (1+2*D)^((8*a+48)*j))
    let A := (1+eta)^2*timeBudget D
    (∀ e : HostEdge g, (callMass (rootCall (os := os') (L := B) () {e}) n 1).toReal ≤ s) →
    (∀ e f : HostEdge g, e ≠ f → ∀ T : Offer, T ∉ os'.toFinset →
      e.val ∈ faceEdges T → f.val ∈ faceEdges T → ∀ v ∈ Icc (0:ℝ) 1,
      (callMass (rootCall (os := os') (L := B) () {e,f}) n v).toReal ≤ (1+eta)^2*weight D v) →
    (PriorityClockLaw.clockMeasure clockMeasure {x : OfferType os → ℝ |
      decodedCertificateGood (g := g) (os := os) G L.seed M n B 1 (physicalTapeExtend os x)}).toReal ≤
      β * ((((4*a+24)*j : ℕ) : ℝ)*A)^b/(b.factorial : ℝ) := by
  classical
  intro G M os' b j s β A hSingle hPair
  let q := min 1 s
  let w := fun v => (1+eta)^2*weight D v
  let floor := weight D 1
  have hS : 0 ≤ s := mul_nonneg (by positivity) (benchmark_pos hD.le (by norm_num)).le
  have hq : 0 ≤ q := le_min zero_le_one hS
  have hq1 : q ≤ 1 := min_le_left _ _
  have hf : 0 < floor := weight_pos hD.le (by norm_num)
  have hf1 : floor ≤ 1 := by
    unfold floor weight
    apply inv_le_one_of_one_le₀
    nlinarith
  have hW : ∀ v ∈ Icc (0:ℝ) 1, floor ≤ w v := by
    intro v hv
    have ha : floor ≤ weight D v := by
      simpa [floor,weight,scale] using weight_lower hD.le hv
    have hf' : 0 < weight D v := weight_pos hD.le hv.1
    have hh : 1 ≤ (1+eta)^2 := by nlinarith
    exact ha.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hh hf'.le)
  have hI : (∫⁻ t, ENNReal.ofReal (w t) ∂clockMeasure) = ENNReal.ofReal A := scaled_clock_measure hD
  have hA : 0 < A := by
    unfold A timeBudget
    apply mul_pos
    · positivity
    · exact div_pos (Real.log_pos (by linarith)) (by positivity)
  have hLoc := L.local_shape_inputs_from_canonical_call M F hT hOrient ty hTy hHost B n 1
    (Icc (0:ℝ) 1) s w hSingle hPair
  have hLoc1 : ∀ e ∈ L.seed \ L.asResourceForest.retain M,
      (replayPrivateMass (g := g) (os := os) G B n (.inl e) 1 clockMeasure).toReal ≤ q := by
    intro e he
    apply le_min _ (hLoc.1 e he)
    have hh := ENNReal.toReal_mono ENNReal.one_ne_top
      (replayPrivateMass_le_one (g := g) (os := os) G B n (.inl e) 1 clockMeasure)
    simpa using hh
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  have hRaw := L.actual_decoded_certificate_mass_by_seed_pair offers a hSparse F hT hOrient ty hTy
    hTyHost B n 1 clockMeasure (Icc (0:ℝ) 1)
    measurableSet_Icc ((iid_clock_coordinates_unit (I := OfferType os)).mono (fun _ h T => ⟨(h T).1.le,(h T).2⟩))
    w (by unfold w weight; fun_prop) q floor hq hq1 hf hf1 hW
    (by rw [hI]; exact (ENNReal.ofReal_pos.mpr hA).ne')
    (by rw [hI]; exact ENNReal.ofReal_lt_top) hLoc1 hLoc.2
  simp only [hI,ENNReal.toReal_ofReal hA.le] at hRaw
  refine hRaw.trans ?_
  have hInv : floor⁻¹ = 1+2*D := by simp [floor,weight]
  rw [hInv]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold β
  gcongr
  exact min_le_right _ _

end JSP960.BookJointSurvival
