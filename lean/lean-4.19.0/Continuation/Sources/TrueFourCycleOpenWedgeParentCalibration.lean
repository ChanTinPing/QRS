module

public import TrueFourCycleOpenWedgeTransport
public import TrueFourCycleMixedClosedMass
@[expose] public section

/-! In a mixed high-extra certificate all charges are paired physical
birth assays. No survival bound is imposed on a dummy seed singleton. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.Replay JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.OffPathEnvelope
open JSP960.BookPrivateCavity Set MeasureTheory
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def BannedRealParentPairUpper (g : Graph) (os : List Offer)
    (B D : ℕ) (d eta : ℝ) (J : ℕ) : Prop :=
  ∀ ban : Finset Offer, (∀ e∈g.toFinset,(incidence ban e).card≤J) →
    let os' := trimOffers os ban
    ∀ e f : HostEdge g,e≠f→∀ T : Offer,T∈os→T∉os'.toFinset→
      e.val∈faceEdges T→f.val∈faceEdges T→∀ t∈Icc (0:ℝ) 1,
      (callMass (rootCall (os:=os') (L:=B) () {e,f}) D t).toReal≤(1+eta)^2*weight d t

theorem BannedRealParentPairUpper.mono {g : Graph} {os : List Offer}
    {B D J K : ℕ} {d eta : ℝ} (h : BannedRealParentPairUpper g os B D d eta J)
    (hK : K≤J) : BannedRealParentPairUpper g os B D d eta K := by
  intro ban hRow
  exact h ban (fun e he=>(hRow e he).trans hK)

theorem real_parent_pair_price_on_augmented_host
    {g g' : Graph} {os : List Offer} {B D J : ℕ} {d eta : ℝ}
    (h : g.toFinset⊆g'.toFinset) (hi : ∀ U∈os,Eligible g U)
    (hUpper : BannedPrivateUpper g os B D d eta J) :
    BannedRealParentPairUpper g' os B D d eta J := by
  classical
  intro ban hRow os' e f hNe T hT hNot hE hF t ht
  let e₀ : HostEdge g := ⟨e.val,List.mem_toFinset.mpr
    ((eligible_iff_edges.mp (hi T hT)) e.val (mem_faceEdges.mp hE))⟩
  let f₀ : HostEdge g := ⟨f.val,List.mem_toFinset.mpr
    ((eligible_iff_edges.mp (hi T hT)) f.val (mem_faceEdges.mp hF))⟩
  have hs : e₀≠f₀ := fun hh=>hNe (Subtype.ext (congrArg (fun z : HostEdge g => z.val) hh))
  have he : closureHostEdge h e₀=e := Subtype.ext rfl
  have hf : closureHostEdge h f₀=f := Subtype.ext rfl
  have hOffer (U : OfferType os') (a : Edge) (ha : a∈U.val.edges) : a∈g.toFinset :=
    List.mem_toFinset.mpr ((eligible_iff_edges.mp (hi U.val
      ((mem_trim_iff os ban U.val).mp (List.mem_toFinset.mp U.property)).1)) a ha)
  have hMass := closure_callMass (os:=os') h hOffer
    (rootCall (L:=B) () {e₀,f₀}) D t
  have hLift : closureCall h (rootCall (os:=os') (L:=B) () {e₀,f₀}) =
      rootCall () {e,f} := by
    simp [closureCall,rootCall,Finset.map_insert,Finset.map_singleton,he,hf]
  rw [hLift] at hMass
  rw [hMass]
  exact (hUpper ban (fun a ha=>hRow a (h ha))).2 e₀ f₀ hs T hNot hE hF t ht

set_option maxHeartbeats 1300000 in
theorem local_shape_pair_inputs_from_real_parent {m : ℕ} (L : BirthLog m)
    (M : Finset Edge)
    (F : LabelledPlane (Edge ⊕ Fin m))
    (hT : ∀ x p, (x,p) ∈ F.entries none ↔
      x ∈ (L.bipartiteRetention M).nodes ∧ L.bipartiteParent x = p)
    (hOrient : ∀ i, L.parent i false ≤ L.parent i true)
    (ty : Fin m → Offer) (hTy : ∀ i, faceVerts (ty i) = L.birthVertices i)
    {g : Graph} {os : List Offer} (hHost : L.host = g.toFinset) (hTyHost : ∀ i,ty i∈os)
    (B D : ℕ) (W : Set ℝ) (w : ℝ → ℝ) :
    let G := F.mapNodes L.visibleShapeNode
    let os' := trimOffers os G.shapeBan
    (∀ e f : HostEdge g, e ≠ f → ∀ T : Offer, T∈os → T ∉ os'.toFinset →
      e.val ∈ faceEdges T → f.val ∈ faceEdges T → ∀ v ∈ W,
      (callMass (rootCall (os := os') (L := B) () {e,f}) D v).toReal ≤ w v) →
    ∀ j : {j // j ∈ L.eligiblePairedBirths M}, ∀ v ∈ W,
      (replayPrivateMass (g := g) (os := os) G B D (L.decodedPairSlot M F hT hOrient j).val v
        clockMeasure).toReal ≤ w v := by
  classical
  intro G os' hPair
  have hB : G.shapeBan = L.retainedBirthTypes M ty := L.shapeBan_eq M F hT hOrient ty hTy
  have hMeasure (q : ShapeAssayRequest) (v : ℝ) :
      replayPrivateMass (g := g) (os := os) G B D q v clockMeasure =
        callMass (rootCall (os := os') (L := B) () (requestHostFocus g q)) D v :=
    shapeReplay_probability_eq_callMass G B D v q
  intro j v hv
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
  exact hPair e f hne (ty j.val) (hTyHost _) hParent (hIn false) (hIn true) v hv


#print axioms real_parent_pair_price_on_augmented_host
#print axioms local_shape_pair_inputs_from_real_parent
end
end JSP960.TrueFourCycle
