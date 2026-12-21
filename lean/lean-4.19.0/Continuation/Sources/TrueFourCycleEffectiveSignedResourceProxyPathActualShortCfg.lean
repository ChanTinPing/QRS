module

public import TrueFourCycleEffectiveSignedResourceProxyPathNativeConeReadout
public import TrueFourCycleEffectiveSignedResourceProxyPathActualShortDepth
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set Filter
open scoped Classical Topology
noncomputable section

set_option maxHeartbeats 5000000 in
/-- Every valid short cone on the real strong accepted prefix has the
selected exact native configuration and literal chronological cutoffs.
The depth comparison is deterministic; it does not narrow the prefix
law or condition on late clocks. -/
theorem effective_proxy_actual_short_cfg_eventually {c : ℝ} (hc : 0≤c) :
    ∀ᶠ n : ℕ in atTop,∀ (T : Offer) (L v : ℕ) (xs : Fin (L+1)↪ℕ)
      (root0 : {e // e∈faceEdges T}) (t : Fin 3→ℝ)
      (h : PrefixTrace (lowerCommonSteps n)),
      traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h →
      (OwnedMarkedCore.cone v L xs).valid T
        (host (physicalCompleteGraph n) h) root0.val →
      (L:ℝ)≤c*(1+Real.log (n:ℝ))^2 →
      4*L≤nativeTerminalDepth n ∧
      ∃ X,canonicalNativeLongOrdinaryCfg n T L v xs t h=some X ∧ X.t=t := by
  filter_upwards [effective_proxy_actual_logsquare_depth hc,
    eventually_canonical_native_long_ordinary_cfg_is_actual,
    eventually_canonical_native_C4_handoff] with n hD hCfg hPhys
  intro T L v xs root0 t h hGood hValid hShort
  let H := lowerCommonSteps n
  let g := physicalCompleteGraph n
  have hEnd : nativeC4Strong n H (host g h) := by
    simpa only [zero_add] using native_c4_trace_endpoint (nativeC4Strong n) h hGood
  have hG : NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) (host g h) :=
    (hPhys _ hEnd.1.1.1 hEnd.1.2 (native_c4_wheels_restrict hEnd.1.1.2)).1
  exact ⟨hD L hShort,hCfg T L v xs t h hValid.1 hValid.2.1 hG
    hValid.2.2.2.1 hValid.2.2.2.2.1⟩

#print axioms effective_proxy_actual_short_cfg_eventually
end
end JSP960.TrueFourCycle
