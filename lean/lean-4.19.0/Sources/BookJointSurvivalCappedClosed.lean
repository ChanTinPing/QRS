module

public import BookJointSurvivalCappedMass
@[expose] public section

/-! Relative unit-clock bound for the first capped crossing. Actual
private singleton survival is irrelevant; only the earlier pair calls
are compared to the cavity weight. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Replay
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathEnvelope
open JSP960.BookSingleSurvival.OffPathTiming JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookPrivateCavity Timeline
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable local instance : DecidableEq Offer := Classical.decEq _

set_option maxHeartbeats 1500000 in
theorem BirthLog.actual_capped_mass_calibrated {m : ℕ} (L : BirthLog m)
    (M : Finset Edge) (Cmark : ℕ) (hMark : M.card ≤ Cmark)
    (F : LabelledPlane (Edge ⊕ Fin m))
    (hT : ∀ x p, (x,p) ∈ F.entries none ↔
      x ∈ (L.bipartiteRetention M).nodes ∧ L.bipartiteParent x = p)
    (hOrient : ∀ i, L.parent i false ≤ L.parent i true)
    (ty : Fin m → Offer) (hTy : ∀ i, faceVerts (ty i) = L.birthVertices i)
    {g : Graph} {os : List Offer} (hHost : L.host = g.toFinset) (hTyHost : ∀ i, ty i ∈ os)
    (B n : ℕ) {D eta : ℝ} (hD : 0 < D) (hEta : 0 ≤ eta) :
    let G := F.mapNodes L.visibleShapeNode
    let os' := trimOffers os G.shapeBan
    let b := (L.retainedBirths M).card
    let β := (1+2*D)^(4*Cmark)
    let A := (1+eta)^2*timeBudget D
    (∀ e f : HostEdge g, e ≠ f → ∀ T : Offer, T ∉ os'.toFinset →
      e.val ∈ faceEdges T → f.val ∈ faceEdges T → ∀ v ∈ Icc (0:ℝ) 1,
      (callMass (rootCall (os := os') (L := B) () {e,f}) n v).toReal ≤ (1+eta)^2*weight D v) →
    (PriorityClockLaw.clockMeasure clockMeasure {x : OfferType os → ℝ |
      decodedCertificateGood (g := g) (os := os) G ∅ M n B 1 (physicalTapeExtend os x)}).toReal ≤
      β * (((2*Cmark : ℕ) : ℝ)*A)^b/(b.factorial : ℝ) := by
  classical
  intro G os' b β A hPair
  let w := fun v => (1+eta)^2*weight D v
  let floor := weight D 1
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
  have hSingle (e : HostEdge g) : (callMass (rootCall (os := os') (L := B) () {e}) n 1).toReal ≤ 1 := by
    apply (show (callMass (rootCall (os := os') (L := B) () {e}) n 1).toReal ≤
      (1 : ℝ≥0∞).toReal by
        apply ENNReal.toReal_mono ENNReal.one_ne_top
        unfold callMass
        exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ).trans_eq
    exact ENNReal.toReal_one
  have hLoc := L.local_shape_inputs_from_canonical_call M F hT hOrient ty hTy hHost B n 1
    (Icc (0:ℝ) 1) 1 w hSingle hPair
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  have hRaw := L.actual_capped_certificate_mass_by_pair M Cmark hMark F hT hOrient ty hTy
    hTyHost B n 1 clockMeasure (Icc (0:ℝ) 1)
    measurableSet_Icc ((iid_clock_coordinates_unit (I := OfferType os)).mono (fun _ h T => ⟨(h T).1.le,(h T).2⟩))
    w (by unfold w weight; fun_prop) floor hf hf1 hW
    (by rw [hI]; exact (ENNReal.ofReal_pos.mpr hA).ne')
    (by rw [hI]; exact ENNReal.ofReal_lt_top) (fun j v hv => hLoc.2 j v hv)
  simp only [hI,ENNReal.toReal_ofReal hA.le] at hRaw
  have hInv : floor⁻¹ = 1+2*D := by simp [floor,weight]
  rw [hInv] at hRaw
  exact hRaw


end JSP960.BookJointSurvival
