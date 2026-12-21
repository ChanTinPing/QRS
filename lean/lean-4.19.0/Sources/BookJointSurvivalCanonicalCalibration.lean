module

public import BookJointSurvivalCompletedMass
public import BookPrivateCavityShapeReplayMass
public import BookPrivateCavityBannedSingletonIntegration
@[expose] public section

/-! Connect the decoded finite request types to the actual one-focus and
two-focus cavity calibration, on the exact same trimmed host catalogue. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Replay Timeline MeasureTheory
open JSP960.BookPrivateCavity JSP960.BookSingleSurvival.PreparedCalibration
open scoped BigOperators ENNReal
noncomputable local instance : DecidableEq Offer := Classical.decEq _

set_option maxHeartbeats 1300000 in
theorem BirthLog.local_shape_inputs_from_canonical_call {m : ℕ} (L : BirthLog m)
    (M : Finset Edge)
    (F : LabelledPlane (Edge ⊕ Fin m))
    (hT : ∀ x p, (x,p) ∈ F.entries none ↔
      x ∈ (L.bipartiteRetention M).nodes ∧ L.bipartiteParent x = p)
    (hOrient : ∀ i, L.parent i false ≤ L.parent i true)
    (ty : Fin m → Offer) (hTy : ∀ i, faceVerts (ty i) = L.birthVertices i)
    {g : Graph} {os : List Offer} (hHost : L.host = g.toFinset)
    (B D : ℕ) (t : ℝ) (W : Set ℝ) (q : ℝ) (w : ℝ → ℝ) :
    let G := F.mapNodes L.visibleShapeNode
    let os' := trimOffers os G.shapeBan
    (∀ e : HostEdge g,
      (callMass (rootCall (os := os') (L := B) () {e}) D t).toReal ≤ q) →
    (∀ e f : HostEdge g, e ≠ f → ∀ T : Offer, T ∉ os'.toFinset →
      e.val ∈ faceEdges T → f.val ∈ faceEdges T → ∀ v ∈ W,
      (callMass (rootCall (os := os') (L := B) () {e,f}) D v).toReal ≤ w v) →
    (∀ e ∈ L.seed \ L.asResourceForest.retain M,
      (replayPrivateMass (g := g) (os := os) G B D (.inl e) t clockMeasure).toReal ≤ q) ∧
    ∀ j : {j // j ∈ L.eligiblePairedBirths M}, ∀ v ∈ W,
      (replayPrivateMass (g := g) (os := os) G B D (L.decodedPairSlot M F hT hOrient j).val v
        clockMeasure).toReal ≤ w v := by
  classical
  intro G os' hSingle hPair
  have hB : G.shapeBan = L.retainedBirthTypes M ty := L.shapeBan_eq M F hT hOrient ty hTy
  have hMeasure (q : ShapeAssayRequest) (v : ℝ) :
      replayPrivateMass (g := g) (os := os) G B D q v clockMeasure =
        callMass (rootCall (os := os') (L := B) () (requestHostFocus g q)) D v :=
    shapeReplay_probability_eq_callMass G B D v q
  constructor
  · intro e he
    have hE : e ∈ g.toFinset := hHost ▸ (Finset.mem_filter.mp (L.seedWithin (Finset.mem_sdiff.mp he).1)).1
    let e' : HostEdge g := ⟨e,hE⟩
    let c := rootCall (os := os') (L := B) () {e'}
    rw [hMeasure,requestHostFocus_eq (.inl e) c (by simp [c,e',physicalCall,rootCall,physicalFocus,shapeRequestFocus])]
    exact hSingle e'
  · intro j v hv
    let i := (L.choosePaidTarget M j).child
    let req := (L.decodedPairSlot M F hT hOrient j).val
    have hMem (b : Bool) : L.bornEdge j.val b ∈ g.toFinset := by
      rw [← hHost]
      exact (Finset.mem_filter.mp (L.ordinaryWithin (L.bornEdge_ordinary j.val b))).1
    let e : HostEdge g := ⟨L.bornEdge j.val false,hMem false⟩
    let f : HostEdge g := ⟨L.bornEdge j.val true,hMem true⟩
    have hne : e ≠ f := by
      intro h
      have hh : (j.val,false) = (j.val,true) := L.birth_code_injective (congrArg Subtype.val h)
      exact Bool.noConfusion (congrArg Prod.snd hh)
    have hj : j.val ∈ L.retainedBirths M := by
      have hJ := ((L.asResourceForest.mem_chainNodes_iff M _).mp (L.choosePaidTarget M j).link.1).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(L.choosePaidTarget M j).rootSide,hJ⟩
    have hParent : ty j.val ∉ os'.toFinset := by
      intro hh
      have hNot := (mem_trim_iff os G.shapeBan _).mp (List.mem_toFinset.mp hh)
      exact hNot.2 (hB.symm ▸ Finset.mem_image.mpr ⟨j.val,hj,rfl⟩)
    have hIn (b : Bool) : L.bornEdge j.val b ∈ faceEdges (ty j.val) := by
      rw [L.birthFace_edges j.val (hTy j.val)]
      cases b <;> simp
    let c := rootCall (os := os') (L := B) () {e,f}
    have hFocus : (physicalCall c).focus = shapeRequestFocus req := by
      change (physicalCall c).focus = shapeRequestFocus
        (.inr ((L.label j.val,L.pivot j.val),(L.label i,L.pivot i)))
      simp [c,e,f,physicalCall,rootCall,physicalFocus,shapeRequestFocus,
        L.canonical_spoke_recovery j.val false (hOrient j.val),
        L.canonical_spoke_recovery j.val true (hOrient j.val)]
    change (replayPrivateMass G B D req v clockMeasure).toReal ≤ w v
    rw [hMeasure,requestHostFocus_eq req c hFocus]
    exact hPair e f hne (ty j.val) hParent (hIn false) (hIn true) v hv

end JSP960.BookJointSurvival
