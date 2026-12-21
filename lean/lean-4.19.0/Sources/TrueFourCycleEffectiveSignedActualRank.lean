module

public import TrueFourCycleEffectiveSignedNativeNonautonomous
public import TrueFourCycleEffectiveMixedActualSharedGuard
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Finset Filter Set JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.GlobalRankLaw JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival.PrefixExpectation JSP960.BookSingleSurvival.PrefixMixture
open scoped Classical Topology BigOperators
noncomputable section

/-- Operator control on the actual accepted-cut graph.  The positive
cavity baseline is part of the conclusion, not an input for the rank test. -/
def effectiveActualSignedOperatorGood (N : ℕ) (v : ℝ) (g : Graph) : Prop :=
  let i := lowerCommonSteps N
  let h := sharedBFLD N i
  let ζ := nativeDegreeMovingStripe N i
  let X := (N:ℝ)^v
  let T := liveProposals (physicalCompleteOffers N) g
  let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
  let C := physicalCatalog g T hw
  ∃ τ : CutFace T, ∃ M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T)),
    Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M) ∧
    ∀ (u : GraphVertex g) (right : Bool) (α β : ℝ), 0≤α → α≤β → β≤degreeGateNormHorizon h →
      let θ := fun e=>effectiveCavityPhaseRatio C τ M h (degreeGateNormHorizon h) e
      let B := effectiveMatrixCLM (I:=effectivePhysicalSpoke g u) (effectivePhysicalLink g u h)
      let W := fun t=>effectiveMatrixCLM (I:=effectivePhysicalSpoke g u)
        (effectiveWeightedLink (effectivePhysicalLink g u h) (effectivePhysicalArrivalRatio g u θ t)
          (effectivePhysicalRimRatio g u θ t))
      let E := effectiveOrderedEvolution right α W β
      effectiveTwoMarginals E (2*X) ∧
        effectiveTwoMarginals (E-NormedSpace.exp ℝ ((-(β-α)) • B)) (12000*X^5*ζ*(β-α))

set_option maxHeartbeats 1800000 in
theorem effective_actual_rank_signed_operator_good {a c v : ℝ}
    (ha : 0<a) (hΓ : a<canonicalBFLGamma) (haε : a/4≤2*sharedCutEta)
    (hc : 0<c) (hca : 6*c≤a) (hcw : 6*c≤2*sharedCutEta) (hcm : 6*c≤1/2)
    (hv : 0<v) (hvε : v≤canonicalBFLGamma/10000) (q : ℝ) (hq : 0≤q) :
    ∀ᶠ N : ℕ in atTop,
      prob (actualRankLaw (physicalCompleteOffers N))
        (fun u=>decide (¬effectiveActualSignedOperatorGood N v (t4ActualPrefixHost N u)))≤
        8*(N:ℝ)^(-q) := by
  obtain ⟨r,hGuard⟩ := effective_mixed_actual_shared_guard_loss ha hΓ hc hca hcw hcm q hq
  filter_upwards [hGuard,effective_native_signed_nonauto ha haε hv hvε] with N hLoss hFlow
  refine le_trans ?_ hLoss
  unfold prob
  apply Finset.sum_le_sum
  intro u hu
  apply mul_le_mul_of_nonneg_left _ ((actualRankLaw (physicalCompleteOffers N)).weight_nonneg u hu)
  cases H : actualRankGate (physicalCompleteOffers N) (lowerCommonSteps N) (physicalCompleteGraph N)
      (effectiveActualMixedSharedGuard N r a) u with
  | false => by_cases h : effectiveActualSignedOperatorGood N v (t4ActualPrefixHost N u) <;> simp [H,h,bit]
  | true =>
    have HG := (effective_mixed_prefix_endpoint_shared N r a u H).2
    have H' : effectiveActualSignedOperatorGood N v (t4ActualPrefixHost N u) :=
      hFlow r (lowerCommonSteps N) _ HG
    simp [H,H',bit]

#print axioms effective_actual_rank_signed_operator_good
end
end JSP960.TrueFourCycle
