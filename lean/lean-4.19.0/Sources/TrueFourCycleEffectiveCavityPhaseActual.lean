module

public import TrueFourCycleEffectiveCavityPhaseRatio
public import BookPrivateCavitySameMStaticTrueDegreeGateHostMovingBaselineActual
public import TerminalDegreeNativeMovingStripeFeasible
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Finset Filter Set JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 2000000 in
theorem effective_native_phase_family_of_strong_prefix {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) :
    ∀ᶠ N : ℕ in atTop, ∀ r i : ℕ, ∀ g, degreeGateStrongPrefix N r a i g →
      let h := sharedBFLD N i
      let ζ := nativeDegreeMovingStripe N i
      let X := (N:ℝ)^v
      let A := physicalCompleteOffers N
      let T := liveProposals A g
      let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
      let C := physicalCatalog g T hw
      ∃ (τ : CutFace T) (M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T))),
        Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M) ∧
        (∀ e, Continuous (effectiveCavityPhaseRatio C τ M h (degreeGateNormHorizon h) e)) ∧
        ∀ e t, |effectiveCavityPhaseRatio C τ M h (degreeGateNormHorizon h) e t-1|≤1000*X^3*ζ := by
  filter_upwards [degree_gate_moving_actual_baseline ha hv haε,
    native_moving_stripe_jet_feasible v hv hvε,eventually_ge_atTop (12:ℕ)] with N hBase hFeas hN
  intro r i g hg h ζ X A T hw C
  have hi : i≤lowerCommonSteps N := hg.1.1.1.1
  have hh : 0<h := zero_lt_one.trans_le (native_moving_stripe_pointwise N hN i hi).1
  have hEq : h=wheelCutDensity N (lowerCommonM₀ N) i := by
    unfold h
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  obtain ⟨_,hX,hInv,_,hz,hR,hzLarge,hzSmall,_⟩ := hFeas i hi
  change 1≤X at hX
  change ζ≤1 at hz
  change 2200*X^3*ζ≤1 at hzLarge
  have hζ : 0≤ζ := (one_div_pos.mpr hh).le.trans hInv
  have hXB : 500*X^3*ζ≤1 := by
    nlinarith only [hzLarge,mul_nonneg (pow_nonneg (show 0≤X by linarith only [hX]) 3) hζ]
  obtain ⟨t,ht⟩ := degree_gate_t4_good_nonempty N hN a ha i g hg.1
  let τ : CutFace T := ⟨t,ht⟩
  obtain ⟨M,hM⟩ := degree_gate_parameter_vector_limit C τ
  have hBase' := hBase r i g hg X ζ hX (by simpa only [←hEq] using hR) le_rfl hz le_rfl
    (by simpa only [←hEq] using hInv) hzSmall τ M hM
  refine ⟨τ,M,hM,fun e=>effective_cavity_phase_ratio_continuous C τ M h _ e,?_⟩
  intro e t
  have hRatio := effective_cavity_phase_ratio_close C τ M hM hh hXB
    (fun s hs e=>(hBase' s hs.1.le (by simpa only [←hEq] using hs.2) 0 (by norm_num)).1 s ⟨hs.1.le,le_rfl⟩ e) e t
  exact hRatio.trans_eq (by ring)

#print axioms effective_native_phase_family_of_strong_prefix
end
end JSP960.TrueFourCycle
