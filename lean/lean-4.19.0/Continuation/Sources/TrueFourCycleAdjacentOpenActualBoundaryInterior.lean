module

-- Source only. Exact signed split of the same actual physical short head.
public import TrueFourCycleAdjacentOpenNativeRetainedRow
public import TrueFourCycleAdjacentOpenNativeInteriorHead
public import TrueFourCycleAdjacentOpenSamePrivateMain
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset Set MeasureTheory Matrix JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookPrivateCavity
open scoped Classical BigOperators Topology
noncomputable section

def adjacentOpenCommonBoundaryHead (n : ℕ) (g : Graph) (u : GraphVertex g)
    (law : CutEdge g→Measure ℝ) : Matrix (effectivePhysicalSpoke g u) (effectivePhysicalSpoke g u) ℝ :=
  fun a b=>∑ L∈adjacentOpenActualShortLengths n,
    ∑ x : AdjacentEndpointFunctions g u L (offEndpoint u.val a.val.val) (offEndpoint u.val b.val.val),
      let ν := effectiveLabelPathLifetimes x.val (fun e=>law e.val) (effectiveProxyFullRimLaw g u law)
      let V := effectiveProxySignedSpokePiece (fun _=>clockMeasure) ν 1 1
      V 0+V (Fin.last L)

def adjacentOpenSamePrivateFiniteMain (n : ℕ) (g : Graph) (u : GraphVertex g) (D : ℝ)
    (θ : CutEdge g→ℝ→ℝ) : Matrix (effectivePhysicalSpoke g u) (effectivePhysicalSpoke g u) ℝ :=
  let I := effectivePhysicalSpoke g u
  let U := degreeGateNormHorizon D
  let K := adjacentOpenNativeLongStart n-1
  let F := fun t=>effectiveMatrixCLM (I:=I)
    (effectiveWeightedLink (effectivePhysicalLink g u D)
      (effectivePhysicalArrivalRatio g u θ t) (effectivePhysicalRimRatio g u θ t))
  let R := effectiveNativeRimMatrix g u D θ
  let m := fun x : I=>fun s=>Real.exp (-s)*θ x.val s
  let Z := effectiveNormalizedSpokeCentre R m
  let μ₀ := (volume : Measure (ℝ×ℝ)).restrict (Icc 0 U ×ˢ Icc 0 U)
  let μ₁ := (volume : Measure ℝ).restrict (Icc 0 U)
  let P₀ (p : ℕ×ℕ) := effectiveEntryIntegral μ₀ (fun z=>
    effectiveOperatorMatrix (orderedLinkDyson false z.1 F (fun _=>1) p.1 U) *
    Z z*(effectiveOperatorMatrix (orderedLinkDyson false z.2 F (fun _=>1) p.2 U))ᵀ)
  let P₁ (p : ℕ×ℕ) := effectiveEntryIntegral μ₁ (fun s=>
    effectiveOperatorMatrix (orderedLinkDyson false s F (fun _=>1) p.1 U) *
    (Real.exp s • R s)*(effectiveOperatorMatrix (orderedLinkDyson false s F (fun _=>1) p.2 U))ᵀ)
  adjacentOpenEndpointWeighted (fun x=>m x U) (fun x=>m x U)
    ((∑ p∈effectiveProxyTotalLengthPairs K 2,P₀ p)+(∑ p∈effectiveProxyTotalLengthPairs K 1,P₁ p))

set_option maxHeartbeats 7500000 in
/-- The two boundary contributions are kept at their finite true
depth. The interiors alone are replaced by signed chronological
operators; the correction outside the native short length has exact
zero L=1 contribution for an actually absent closing edge. -/
theorem adjacent_open_short_boundary_interior_exact
    (n : ℕ) (g : Graph) (u : GraphVertex g) {D : ℝ}
    (hD : 0<D) (hM : 1≤adjacentOpenNativeLongStart n)
    (hG : ∀ e∈g.toFinset,e.1<e.2)
    (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)]
    (hLaw : ∀ e,Continuous (offLifetimeTail (law e)))
    (θ : CutEdge g→ℝ→ℝ) (hθ : ∀ e,Continuous (θ e))
    (hPhys : ∀ z∈Icc 0 (degreeGateNormHorizon D),effectiveLinkPhysicalTime D z∈Icc (0:ℝ) 1)
    (hTail : ∀ e z,z∈Icc 0 (degreeGateNormHorizon D)→
      offLifetimeTail (law e) (effectiveLinkPhysicalTime D z)=Real.exp (-z)*θ e z)
    (a b : effectivePhysicalSpoke g u) (hKeep : adjacentOpenPhysicalMissingPair g u a b) :
    adjacentOpenCommonRetainedHead n g u law a b =
      (adjacentOpenCommonBoundaryHead n g u law+adjacentOpenSamePrivateFiniteMain n g u D θ) a b := by
  let I := effectivePhysicalSpoke g u
  let U := degreeGateNormHorizon D
  let K := adjacentOpenNativeLongStart n-1
  let S := adjacentOpenActualShortLengths n
  let W (L : ℕ) := AdjacentEndpointFunctions g u L (offEndpoint u.val a.val.val) (offEndpoint u.val b.val.val)
  let P (L : ℕ) := {w : Fin (L+1)→I // w 0=a ∧ w (Fin.last L)=b}
  let ν (L : ℕ) (x : Fin (L+1)→I) := effectiveLabelPathLifetimes x
    (fun e=>law e.val) (effectiveProxyFullRimLaw g u law)
  let B (L : ℕ) (x : Fin (L+1)→I) :=
    ∑ k : Fin (L-1),effectiveProxySignedSpokePiece (fun _=>clockMeasure)
      (ν L x) 1 1 ⟨k.val+1,by have := k.isLt;omega⟩
  let C (L : ℕ) (x : Fin (L+1)→I) :=
    ∑ k : Fin L,effectiveProxySignedFacePiece (fun _=>clockMeasure) (ν L x) 1 1 k
  have hS : S⊆range (K+1) := by
    intro L hL
    have h := mem_range.mp (mem_filter.mp hL).1
    apply Finset.mem_range.mpr
    dsimp only [K]
    omega
  have hSEq : S=(range (K+1)).filter (fun L=>2≤L) := by
    unfold S adjacentOpenActualShortLengths
    rw [show K+1=adjacentOpenNativeLongStart n from Nat.sub_add_cancel hM]
  have hSplit : adjacentOpenCommonRetainedHead n g u law a b =
      adjacentOpenCommonBoundaryHead n g u law a b+
      ((∑ L∈S,∑ x : P L,B L x.val)+(∑ L∈S,∑ x : P L,C L x.val)) := by
    let e (L : ℕ) : W L ≃ P L :=
      { toFun := fun x=>⟨x.val,effective_physical_offendpoint_injective g u hG x.property.1,
          effective_physical_offendpoint_injective g u hG x.property.2⟩
        invFun := fun x=>⟨x.val,congrArg (fun a : I=>offEndpoint u.val a.val.val) x.property.1,
          congrArg (fun a : I=>offEndpoint u.val a.val.val) x.property.2⟩
        left_inv := fun _=>rfl
        right_inv := fun _=>rfl }
    have hSBE (L : ℕ) : (∑ x : W L,B L x.val)=(∑ x : P L,B L x.val) :=
      Equiv.sum_comp (e L) (fun x : P L=>B L x.val)
    have hSCE (L : ℕ) : (∑ x : W L,C L x.val)=(∑ x : P L,C L x.val) :=
      Equiv.sum_comp (e L) (fun x : P L=>C L x.val)
    unfold adjacentOpenCommonRetainedHead adjacentOpenCommonBoundaryHead
    simp only [adjacentOpenCommonRetainedWord,sum_add_distrib,add_assoc]
    -- The third/fourth terms in the retained word are exactly B and C.
    congr 1
    congr 1
    exact congrArg₂ (· + ·) (sum_congr (show S=S from rfl) (fun L _=>hSBE L))
      (sum_congr (show S=S from rfl) (fun L _=>hSCE L))
  rw [hSplit,Matrix.add_apply]
  congr 1
  have hU : U∈Icc 0 U := ⟨(degree_gate_normal_horizon_pos D hD).le,le_rfl⟩
  have ht : effectiveLinkPhysicalTime D U=1 := degree_gate_normal_time_final D hD
  have hi := adjacent_open_retained_interior_phase_exact g u hD hU hU law hLaw θ hθ
    hPhys hTail K S hS a b
  dsimp only at hi
  rw [ht] at hi
  have ha := hTail a.val U hU
  have hb := hTail b.val U hU
  rw [ht] at ha hb
  change (law a.val (Ioi (1:ℝ))).toReal=_ at ha
  change (law b.val (Ioi (1:ℝ))).toReal=_ at hb
  rw [ha,hb,min_self] at hi
  change (∑ L∈S,∑ x : P L,B L x.val)+(∑ L∈S,∑ x : P L,C L x.val)=_ at hi
  rw [hi]
  unfold adjacentOpenSamePrivateFiniteMain adjacentOpenEndpointWeighted
  dsimp only
  rw [hSEq]
  simp only [Matrix.add_apply,Matrix.sum_apply]
  have hZero := adjacent_open_native_missing_face_order_zero g u D U θ
    (fun t=>effectiveMatrixCLM (I:=I) (effectiveWeightedLink (effectivePhysicalLink g u D)
      (effectivePhysicalArrivalRatio g u θ t) (effectivePhysicalRimRatio g u θ t))) a b hKeep
  have hFold := adjacent_open_short_interior_index_same_missing K
    (fun p=>effectiveEntryIntegral ((volume : Measure (ℝ×ℝ)).restrict (Icc 0 U ×ˢ Icc 0 U)) (fun z=>
      effectiveOperatorMatrix (orderedLinkDyson false z.1
        (fun t=>effectiveMatrixCLM (I:=I) (effectiveWeightedLink (effectivePhysicalLink g u D)
          (effectivePhysicalArrivalRatio g u θ t) (effectivePhysicalRimRatio g u θ t))) (fun _=>1) p.1 U) *
      effectiveNormalizedSpokeCentre (effectiveNativeRimMatrix g u D θ)
        (fun x : I=>fun s=>Real.exp (-s)*θ x.val s) z *
      (effectiveOperatorMatrix (orderedLinkDyson false z.2
        (fun t=>effectiveMatrixCLM (I:=I) (effectiveWeightedLink (effectivePhysicalLink g u D)
          (effectivePhysicalArrivalRatio g u θ t) (effectivePhysicalRimRatio g u θ t))) (fun _=>1) p.2 U))ᵀ) a b)
    (fun p=>effectiveEntryIntegral ((volume : Measure ℝ).restrict (Icc 0 U)) (fun z=>
      effectiveOperatorMatrix (orderedLinkDyson false z
        (fun t=>effectiveMatrixCLM (I:=I) (effectiveWeightedLink (effectivePhysicalLink g u D)
          (effectivePhysicalArrivalRatio g u θ t) (effectivePhysicalRimRatio g u θ t))) (fun _=>1) p.1 U) *
      (Real.exp z • effectiveNativeRimMatrix g u D θ z) *
      (effectiveOperatorMatrix (orderedLinkDyson false z
        (fun t=>effectiveMatrixCLM (I:=I) (effectiveWeightedLink (effectivePhysicalLink g u D)
          (effectivePhysicalArrivalRatio g u θ t) (effectivePhysicalRimRatio g u θ t))) (fun _=>1) p.2 U))ᵀ) a b) hZero
  dsimp only at hFold
  rw [hFold]
  ring

#print axioms adjacent_open_short_boundary_interior_exact
end
end JSP960.TrueFourCycle
