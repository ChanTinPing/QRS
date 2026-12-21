module

-- Source-only: calibrate the actual limiting suffix field itself at t=1 for the passive Gram.
public import TrueFourCycleAdjacentNativeGramFromField
public import TrueFourCycleEffectiveCavityPhaseActual
public import TrueFourCycleEffectiveSignedResourceProxyPathOperatorSameField
public import BookSingleSurvivalGlobalRankLaw
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set MeasureTheory Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.FirstMoment JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.GlobalRankLaw
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 4500000 in
theorem eventually_adjacent_native_terminal_field_profile {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v) (hvε : v≤canonicalBFLGamma/10000) :
    ∀ᶠ N : ℕ in atTop,∀ r i : ℕ,∀ g,degreeGateStrongPrefix N r a i g →
      let D := sharedBFLD N i
      let ζ := nativeDegreeMovingStripe N i
      let Q := degreeGateModelQ D 1
      ∀ (T : Finset Offer),T=liveProposals (physicalCompleteOffers N) g →
      ∀ (hw : ∀ U∈T,Eligible g U),
      let Γ := physicalCatalog g T hw
      ∀ (K : C(ClockWindow,(CutEdge g×CutFace T)→ℝ)),Tendsto Γ.depthMap atTop (𝓝 K) →
      ∀ e,|Γ.survive (extendMap K) e 1-Q|≤Q*(1000*((N:ℝ)^v)^3*ζ) := by
  filter_upwards [effective_native_phase_family_of_strong_prefix ha haε hv hvε,
    eventually_ge_atTop (12:ℕ)] with N hN hn
  intro r i g hg D ζ Q T hT
  subst T
  intro hw Γ K hK e
  obtain ⟨σ,L,hL,_,hClose⟩ := hN r i g hg
  have hD : 0<D :=
    zero_lt_one.trans_le (native_moving_stripe_pointwise N hn i hg.1.1.1.1).1
  let U := degreeGateNormHorizon D
  have hU : 0≤U := (degree_gate_normal_horizon_pos D hD).le
  have hT : effectiveLinkPhysicalTime D U=1 := by
    unfold U degreeGateNormHorizon effectiveLinkPhysicalTime
    rw [show 2*(Real.log (1+2*D)/2)=Real.log (1+2*D) by ring,
      Real.exp_log (show 0<1+2*D by positivity)]
    rw [show 1+2*D-1=2*D by ring,div_self (show 2*D≠0 by positivity)]
  have hQ : Real.exp (-U)=Q := by simp [Q,U,degreeGateNormHorizon,degreeGateModelQ]
  have hEx : Γ.survive (extendMap K) e (effectiveLinkPhysicalTime D U)=
      Real.exp (-U)*effectiveCavityPhaseRatio Γ σ L D U e U :=
    effective_proxy_operator_is_same_private_field Γ σ K hK L hL hD ⟨hU,le_rfl⟩ e
  rw [hT,hQ] at hEx
  rw [hEx,show Q*effectiveCavityPhaseRatio Γ σ L D U e U-Q =
    Q*(effectiveCavityPhaseRatio Γ σ L D U e U-1) by ring,
    abs_mul,abs_of_nonneg (show 0≤Q by unfold Q degreeGateModelQ; positivity)]
  exact mul_le_mul_of_nonneg_left (hClose e U) (by unfold Q degreeGateModelQ; positivity)

theorem adjacent_native_suffix_equals_live_catalog (N : ℕ) (g : Graph) :
    (suffixCatalog (physicalCompleteOffers N) g).toFinset=
      liveProposals (physicalCompleteOffers N) g :=
  suffix_catalog_set _ _

#print axioms eventually_adjacent_native_terminal_field_profile
end
end JSP960.TrueFourCycle
