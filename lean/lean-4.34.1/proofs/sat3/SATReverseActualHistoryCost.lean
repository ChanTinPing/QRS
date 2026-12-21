module

public import SATReversePhysicalDischarge
@[expose] public section

/-! Chain rule and Palm reversal with all denominators paid by the
original edge law. What remains after this step is a bare nonnegative
address sum; no comparison history weights occur on the right. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set Filter MeasureTheory ProbabilityTheory InformationTheory Finset
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def signIntensity (s : Bool) : ℝ≥0∞ :=
  (3*ENNReal.ofReal Boundary.density) * probeMeasure fairBitLaw {s}

theorem livePortMass_physical (d : ℕ) (b : SignedLiteralEdgeReport d)
    (h : (nativeLiteralWordSides d).portMass b ≠ 0) :
    (nativeLiteralWordSides d).portMass b =
    signIntensity b.1 * physicalEdgeJoint (splitPublicCell d b.2) := by
  have hc : wordSocketLaw (actualClauseSignedWordLaw d) {b} ≠ 0 := by
    rw [actualClauseSigned_socket]
    exact h
  have hp := (reachedSignedClause_cell_valid d b.1 b.2 hc).1
  have he : signedActualEdgeReport d ⁻¹' ({b} : Set (SignedLiteralEdgeReport d))=
      rootPublicCell d b.2 ×ˢ {b.1} := by
    ext w
    change (w.2,literalEdgeReport d w.1)=(b.1,b.2) ↔ literalEdgeReport d w.1=b.2 ∧ w.2=b.1
    rw [Prod.mk.injEq,and_comm]
  change realSignedSocketIntensity d {b} = _
  rw [realSignedSocketIntensity,_root_.smul_apply,smul_eq_mul,signedActualEdgeLaw,
    Measure.map_apply (signedActualEdgeReport_measurable d) (measurableSet_singleton _),he,Measure.prod_prod,
    measure_congr (rootCell_depth_suffices d b.2 hp), physicalEdgeJoint,
    Measure.map_apply bipartiteSplit_measurable (splitPublicCell_measurable d b.2),signIntensity]
  ac_rfl

def actualAddressBill (d : ℕ) (s : Bool) (F : PhysicalCuts d)
    (k : ℕ) (b : SignedLiteralEdgeReport d) : ℝ≥0∞ :=
  if (nativeLiteralWordSides d).portMass b=0 then 0 else
  signIntensity b.1 * actualRouteRead (nativeLiteralWordSides d)
    (nativeAlternating k s).reverse b
    (fun a q=>cutBill d b.2 (F a b q.reverse) (afterRoute s q.reverse))

theorem physicalAddressBound (d : ℕ) (s : Bool) (F : PhysicalCuts d)
    (k : ℕ) (b : SignedLiteralEdgeReport d) :
    let W := nativeLiteralWordSides d
    W.portMass b*actualRouteRead W (nativeAlternating k s).reverse b
        (fun a q=>physicalPathCharge d s F a b q.reverse) ≤
    actualAddressBill d s F k b := by
  intro W
  by_cases h : W.portMass b=0
  · rw [h,zero_mul]
    exact bot_le
  rw [actualAddressBill,ite_eq_right h,actualRouteRead_sum,actualRouteRead_sum,
    ← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left]
  apply (_root_.tsum_le_tsum (α := ENNReal))
  intro p
  let c := p.val.2.mass W
  let q := p.val.2.reverse
  have hq := physicalPathCharge_discharged d s F p.val.1 b q h
  have he : W.portMass b = signIntensity b.1 * physicalEdgeJoint (splitPublicCell d b.2) :=
    livePortMass_physical d b h
  rw [he]
  refine le_trans (le_of_eq ?_) (mul_le_mul_right (mul_le_mul_right hq c) (signIntensity b.1))
  dsimp only [q,c,W,splitPublicCell]
  ac_rfl

theorem physicalHistory_actualCharge (d D R n : ℕ) (s : Bool) (F : PhysicalCuts d) :
    let W := nativeLiteralWordSides d
    let C := physicalWordComparison d s F
    (∑' a,W.portMass a * klDiv (markedTrace (nativeQueueKernel W D ⟨[],R,s,a⟩) n)
        (markedTrace (comparedQueueKernel W C D R s a) n)) ≤
    ∑ k∈range (R+1),∑' b,actualAddressBill d s F k b :=
  (physicalHistory_KL d D R n s F).trans
    (sum_le_sum (fun k _=>(_root_.tsum_le_tsum (α := ENNReal)) (physicalAddressBound d s F k)))

#print axioms physicalHistory_actualCharge
end Response.SATModel.ReverseReport
