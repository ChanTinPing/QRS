module

public import TrueFourCycleEffectiveMixedShortNativeGate
public import TrueFourCycleEffectiveMixedNeutralScalarCharges
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset Filter
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Classical BigOperators Topology
noncomputable section

set_option maxHeartbeats 1700000 in
theorem effective_short_native_neutral_wheel_mean (p q : ℕ) {a : ℝ} (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop,
      let h := lowerCommonD N
      ∀ (U : ℝ), 0≤U → U≤degreeGateNormHorizon h →
      ∀ (good : Graph→Prop) (w : ∀ G : Graph,effectivePhysicalClosedPath G (p+q) h→ℝ),
      (∀ (G : Graph), good G →
        let T := liveProposals (physicalCompleteOffers N) G
        let hw : ∀ b∈T,Eligible G b := fun _ hb=>(mem_filter.mp hb).2
        let C := physicalCatalog G T hw
        ∃ (τ : CutFace T) (M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge G) (CutFace T))),
          Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M) ∧
          let θ := fun e=>effectiveCavityPhaseRatio C τ M h (degreeGateNormHorizon h) e
          (∀ e t,1/2≤θ e t ∧ θ e t≤2) ∧
          (∀ u t i j,|effectiveWeightedLink (effectivePhysicalLink G u h)
              (effectivePhysicalArrivalRatio G u θ t) (effectivePhysicalRimRatio G u θ t) i j|≤4/h) ∧
          ∀ b,w G b=effectiveNativeShortClosedSpokeAmplitude G b.1 h θ (p:=p) (q:=q) b.2.1 U U) →
      guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
        (effectivePhysicalWeightedClosedPaths N (p+q) h (fun G b=>if good G then w G b else 0))
        (lowerCommonSteps N) 0 (physicalCompleteGraph N) ≤
        2*(4^(p+q+2)*2*(U^p/(p.factorial:ℝ))*(U^q/(q.factorial:ℝ))*U*Real.exp U)*
          (N:ℝ)*h := by
  filter_upwards [effective_short_weighted_paths_extra_gate (p+q) ha,
    eventually_ge_atTop (12:ℕ)] with N hMean hN
  intro h U hU hUS good w hCfg
  have hD : h=sharedBFLD N (lowerCommonSteps N) := rfl
  have hh : 0<h := by
    rw [hD]
    exact zero_lt_one.trans_le (native_moving_stripe_pointwise N hN _ le_rfl).1
  apply hMean h _ (by positivity) good w
  intro G b hg
  let T := liveProposals (physicalCompleteOffers N) G
  have hw : ∀ o∈T,Eligible G o := fun _ ho=>(mem_filter.mp ho).2
  obtain ⟨τ,M,hM,hθ,hEntry,hEq⟩ := hCfg G hg
  rw [hEq b]
  apply effective_short_neutral_spoke_scalar p q hh hU
  exact effective_native_short_closed_spoke_abs G b.1 T hw hh b.2.1 hU hU hUS hUS
    τ M hM hθ (hEntry b.1)

#print axioms effective_short_native_neutral_wheel_mean
end
end JSP960.TrueFourCycle


