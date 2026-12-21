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
/-- The literal native accepted-prefix neutral cone score, in the
same finite effective law used by the owner transfer.  The orientation
test is on the original second label, before canonicalization. -/
theorem effective_proxy_native_neutral_cell_exact
    (n : ℕ) (T : Offer) {L : ℕ} (v : ℕ) (xs : Fin (L+1)↪ℕ)
    (roots : Fin 3→{e // e∈faceEdges T}) (s : ℝ)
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
    let t := nativeConeCanonicalHorizons roots ![s,s,0] v xs
    ∀ y,canonicalNativeLongOrdinaryCfg n T L v xs t h=some y → y.t=t →
    let ν := fun i=>nativeEffectivePortLifeLaw (os:=os) (B:=2*q) ban (q/2-1)
        (nativePathPort (NativeConeCfg.spoke y) (NativeConeCfg.rim y) i)
    let P := (Measure.pi (fun _ : Fin L=>clockMeasure)).prod (Measure.pi ν)
    nativeConeCanonicalEffectiveCell n T v xs roots ![s,s,0] h =
      if (roots 1).val=coneSpoke v xs (Fin.last L) then
        (∫ x,effectivePathLeftRead s x*effectivePathRightRead s x ∂P) -
          (∫ x,effectivePathLeftRead s x ∂P)*(∫ x,effectivePathRightRead s x ∂P)
      else 0 := by
  intro g os q ban t y hy hyt ν P
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  letI : ∀ i,IsProbabilityMeasure (ν i) := fun i=>by
    unfold ν nativeEffectivePortLifeLaw PriorityClockLaw.clockMeasure
    exact isProbabilityMeasure_map
      (measurable_effective_port_life_on_block ban (nativePathPort (NativeConeCfg.spoke y) (NativeConeCfg.rim y) i) _).aemeasurable
  have hz : ν (.inl (Fin.last L)) (Ioi (0:ℝ))=1 :=
    effective_tetra_native_life_on_timezero ban (nativePathPort (NativeConeCfg.spoke y) (NativeConeCfg.rim y) (.inl (Fin.last L))) _
  rw [effective_proxy_native_canonical_cone_readout n T v xs roots ![s,s,0] h
    hGood hT hValid hLen y hy,hyt]
  exact effective_proxy_native_neutral_canonical_core (os:=os) (B:=2*q)
    ban (q/2-1) roots v xs y.e₂ ν hz s

#print axioms effective_proxy_native_neutral_cell_exact
end
end JSP960.TrueFourCycle
