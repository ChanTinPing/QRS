module

public import TrueFourCycleEffectiveSignedResourceProxyPathLocalActualSeedEnvelope
public import TrueFourCycleEffectiveSignedResourceProxyPathUnifiedLifetimeOperator
public import TrueFourCycleEffectiveSignedResourceProxyPathPolylogScale
public import TrueFourCycleEffectiveRelativeCorePhysicalNumbers
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.Actual JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators Topology
noncomputable section

set_option maxHeartbeats 9000000 in
/-- Use a fixed true triple cutoff r. This is not an eventual bound
uniform over all r; r is chosen before the main limit. -/
theorem eventually_effective_proxy_actual_local_source_fixed_triple {v : ℝ}
    (hv : 0<v) (hvε : v≤canonicalBFLGamma/10000) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ h : PrefixTrace (lowerCommonSteps n),
      let g := host (physicalCompleteGraph n) h
      let T := liveProposals (physicalCompleteOffers n) g
      let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
      let Γ := physicalCatalog g T hw
      let D := lowerCommonD n
      let Ξ := effectiveProxyLiteralCatalogueSources n h
      traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h →
      degreeGateStrongPrefix n r nativeC4CutA (lowerCommonSteps n) g →
      ∃ p : ℝ,0≤p ∧ p≤(n:ℝ)^v ∧ EffectiveProxyLocalSource Γ D p Ξ.1 Ξ.2 := by
  classical
  let c := effectiveProxyNativeShortCoefficient
  have hc : 0≤c := effective_proxy_native_short_coefficient_nonneg
  have ha := native_c4_cut_a_pos
  have hThin : nativeC4CutA/4≤2*sharedCutEta := by
    have H := native_c4_cut_a_thin
    norm_num [sharedCutEta] at H ⊢
    linarith
  let C := 6*((64*c*(4*c+4)+1792)*(r:ℝ)+3)
  have hC : 0≤C := by unfold C; positivity
  obtain ⟨_J,_L,hField⟩ := effective_proxy_actual_unified_lifetime_operator ha hThin hv hvε hc
  filter_upwards [hField,effective_proxy_actual_local_seed_envelopes hv hvε,
    effective_proxy_local_literal_from_seed_bounds,effective_core_physical_numbers hv hvε,
    effective_proxy_fixed_polylog_below_small_power C 6 hv hC,eventually_canonical_native_C4_handoff,
    eventually_ge_atTop (1:ℕ)] with n hF hEnv hFrom hNum hP hHost hn
  intro h g T hw Γ D Ξ hGood hg
  have hEnd : nativeC4Strong n (lowerCommonSteps n) g := by
    simpa only [zero_add] using native_c4_trace_endpoint (nativeC4Strong n) h hGood
  have hBase : NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) g :=
    (hHost _ hEnd.1.1.1 hEnd.1.2 (native_c4_wheels_restrict hEnd.1.1.2)).1
  obtain ⟨K,law,hK,_hPr,hLI,_hLC,hLaw,_⟩ := hF r g hg
  letI : ∀ e,IsProbabilityMeasure (law e) := hLI
  let Z := 1+20*Real.log (n:ℝ)
  let W := c*(1+Real.log (n:ℝ))^2
  let P := (4*c+4)*(1+Real.log (n:ℝ))^4
  let A := (64*W*P+1792)*(r:ℝ)+3
  have hA : 0≤A := by unfold A W P; positivity
  have hN : (1:ℝ)≤n := by exact_mod_cast hn
  have hLog := Real.log_nonneg hN
  have hZ : 1≤Z := by unfold Z; linarith
  have hL : (1+Real.log (n:ℝ))^6≤Z^6 := by
    apply pow_le_pow_left₀ (by linarith)
    unfold Z
    linarith
  have hZA : 6*A≤(n:ℝ)^v := by
    refine (show 6*A≤C*Z^6 from ?_).trans hP
    have H₁ := mul_le_mul_of_nonneg_left hL
      (show 0≤6*64*c*(4*c+4)*(r:ℝ) by positivity)
    have H₂ := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=6) hZ)
      (show 0≤6*(1792*(r:ℝ)+3) by positivity)
    unfold A W P C
    nlinarith only [H₁,H₂]
  have hDval : D=sharedBFLD n (lowerCommonSteps n) := by
    unfold D
    rw [lowerCommonD_matches_wheelDensity,wheel_completeMass_choose]
    rfl
  obtain ⟨hD,hX,_,_,_,hCut,_,_⟩ := hNum (lowerCommonSteps n) le_rfl
  rw [←hDval] at hD hCut
  have hSmall : (2*A)/D≤1/8 := by
    have hX' : (n:ℝ)^v≤((n:ℝ)^v)^5 := by
      simpa only [pow_one] using pow_le_pow_right₀ hX (by decide : (1:ℕ)≤5)
    exact (div_le_div_of_nonneg_right (show 2*A≤((n:ℝ)^v)^5 by linarith) hD.le).trans
      (hCut.trans (by norm_num))
  have hB := hEnv r h hGood hg hBase K hK law hLaw
  exact ⟨6*A,by positivity,hZA,hFrom h nativeC4CutA ha.le hBase A hA hSmall hB.1 hB.2⟩

#print axioms eventually_effective_proxy_actual_local_source_fixed_triple
end
end JSP960.TrueFourCycle
