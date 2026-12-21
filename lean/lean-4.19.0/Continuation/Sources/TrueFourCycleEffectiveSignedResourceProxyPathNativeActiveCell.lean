module

public import TrueFourCycleEffectiveSignedResourceProxyPathNeutralCanonicalOrder
public import TrueFourCycleEffectiveSignedResourceProxyPathNativeConeReadout
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set MeasureTheory
open scoped Classical
noncomputable section

set_option maxHeartbeats 5000000 in
/-- Active literal closed cone at (t,s,s). Only the independent actual
closure tail is taken out of the covariance; both active endpoints
remain on the shared named-mark product and their exact horizons. -/
theorem effective_proxy_native_active_cell_exact
    (n : ℕ) (T : Offer) {L : ℕ} (v : ℕ) (xs : Fin (L+1)↪ℕ)
    (roots : Fin 3→{e // e∈faceEdges T}) (t s : ℝ)
    (h : PrefixTrace (lowerCommonSteps n))
    (hGood : traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h)
    (hT : Eligible (host (physicalCompleteGraph n) h) T)
    (hValid : (OwnedMarkedCore.cone v L xs).valid T
      (host (physicalCompleteGraph n) h) (roots 0).val)
    (hLen : 4*L≤nativeTerminalDepth n) :
    let g := host (physicalCompleteGraph n) h
    let os := seedDisabledCatalog (physicalCompleteOffers n) g T
    let q := nativeTerminalDepth n
    let ban := nativeLongConeBan os (conePathCore v xs)
    ∀ y,canonicalNativeLongOrdinaryCfg n T L v xs ![t,s,s] h=some y →
    y.t=![t,s,s] →
    let ν := fun i=>nativeEffectivePortLifeLaw (os:=os) (B:=2*q) ban (q/2-1)
        (nativePathPort (NativeConeCfg.spoke y) (NativeConeCfg.rim y) i)
    let P := (Measure.pi (fun _ : Fin L=>clockMeasure)).prod (Measure.pi ν)
    nativeConeCanonicalEffectiveCell n T v xs roots ![t,s,s] h =
      offLifetimeTail (nativeEffectivePortLifeLaw (os:=os) (B:=2*q) ban (q/2-1) y.e₂) s *
        ((∫ x,effectivePathLeftRead t x*effectivePathRightRead s x ∂P) -
          (∫ x,effectivePathLeftRead t x ∂P)*(∫ x,effectivePathRightRead s x ∂P)) := by
  intro g os q ban y hy hyt ν P
  have hR := (effective_proxy_native_cone_horizon_abi roots v xs t s).1
  have hy' : canonicalNativeLongOrdinaryCfg n T L v xs
      (nativeConeCanonicalHorizons roots ![t,s,s] v xs) h=some y := by
    simpa only [hR] using hy
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  letI : ∀ i,IsProbabilityMeasure (ν i) := fun i=>by
    unfold ν nativeEffectivePortLifeLaw PriorityClockLaw.clockMeasure
    exact isProbabilityMeasure_map
      (measurable_effective_port_life_on_block ban (nativePathPort (NativeConeCfg.spoke y) (NativeConeCfg.rim y) i) _).aemeasurable
  rw [effective_proxy_native_canonical_cone_readout n T v xs roots ![t,s,s] h
    hGood hT hValid hLen y hy',hyt]
  let ρ := nativeEffectivePortLifeLaw (os:=os) (B:=2*q) ban (q/2-1) y.e₂
  have hI : (fun y : ℝ=>pathBoolWeight (decide (s<y)))=
      (Ioi s).indicator (fun _=>(1:ℝ)) := by
    funext y
    by_cases H : s<y <;> simp [pathBoolWeight,H,Set.indicator]
  have hPass : (∫ y,pathBoolWeight (decide (s<y)) ∂ρ)=offLifetimeTail ρ s := by
    rw [hI,integral_indicator measurableSet_Ioi,integral_const]
    simp [offLifetimeTail,Measure.real]
  change effectivePassiveConeMoment (fun _=>clockMeasure) ν ρ t s s=_
  unfold effectivePassiveConeMoment
  dsimp only
  rw [hPass,←effective_finite_path_covariance_expansion t s (fun _ : Fin L=>clockMeasure) ν]

#print axioms effective_proxy_native_active_cell_exact
end
end JSP960.TrueFourCycle
