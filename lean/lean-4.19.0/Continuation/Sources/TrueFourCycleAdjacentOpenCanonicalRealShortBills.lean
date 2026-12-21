module

-- Source-only: both exact open covariance bills, for every actual accepted prefix cell.
public import TrueFourCycleAdjacentOpenCanonicalActiveRoster
public import TrueFourCycleAdjacentOpenNativeShortCommonLaw
public import TrueFourCycleAdjacentOpenCovarianceLong
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter MeasureTheory Set Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.FirstMoment JSP960.BookSingleSurvival.PrefixMixture
open scoped Classical BigOperators Topology
noncomputable section

set_option maxHeartbeats 13000000 in
/-- Literal trim on short words only. The coarse independent factorial
row/tail pays longer words before this relative comparison is applied. -/
theorem eventually_adjacent_open_canonical_real_short_bills
    {a v c : ℝ} (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) (hc : 0≤c) :
    ∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ h : PrefixTrace (lowerCommonSteps n),
      let G := host (physicalCompleteGraph n) h
      degreeGateStrongPrefix n r a (lowerCommonSteps n) G →
      traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h →
      NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) G →
      let all := physicalCompleteOffers n
      let os := suffixCatalog all G
      let D := lowerCommonD n
      let Γ := physicalCatalog G os.toFinset (fun _ hq=>suffixCatalog_eligible _ _ _ hq)
      let ε := 61481*((n:ℝ)^(-sharedCutEta/2)/Real.sqrt D)
      ∃ (K : C(ClockWindow,(CutEdge G×CutFace os.toFinset)→ℝ)) (law : CutEdge G→Measure ℝ),
        Tendsto Γ.depthMap atTop (𝓝 K) ∧ EffectiveProxyPrivateData Γ (extendMap K) D ∧
        (∀ e,IsProbabilityMeasure (law e)) ∧ (∀ e,Continuous (offLifetimeTail (law e))) ∧
        (∀ e t,t∈Set.Icc (0:ℝ) 1 → offLifetimeTail (law e) t=Γ.survive (extendMap K) e t) ∧
        ∀ (L : ℕ) (w : AdjacentWedgeKey n) (hz : w.v.val∈graphEndpoints G)
          (x : ValidAnchoredInitialLink n L w.v.val w.a.val w.c.val)
          (hLive : adjacentLiteralOpenCellLive G w.v.val x.val.val),
          2≤L → 4*L≤nativeTerminalDepth n → edge w.a.val w.c.val∉G.toFinset →
          (L:ℝ)≤c*(1+Real.log (n:ℝ))^2 →
          let z : GraphVertex G := ⟨w.v.val,hz⟩
          let X : AdjacentOpenRealLabels G z.val L := ⟨x.val.val,hLive.1,hLive.2.1⟩
          let W := adjacentOpenLabelsEmbedding G z L X
          let ν := effectiveLabelPathLifetimes W (fun e=>law e.val) (effectiveProxyFullRimLaw G z law)
          let cell := nativeOpenWedgeCanonicalEffectiveCell n w.triangle w.v.val x.val.val w.roots (fun _=>1) h
          ((1+ε)^(Fintype.card (EffectivePathLifeKey L)-1)≤2 →
            |cell-adjacentOpenPathCovariance ν 1 1|≤adjacentOpenTrimBill ν 1 1 ε) ∧
          |cell|≤((1+ε)^Fintype.card (EffectivePathLifeKey L))^2*adjacentOpenPositiveProbeMass ν 1 1 := by
  filter_upwards [eventually_adjacent_open_live_cell_literal_active,
    eventually_adjacent_open_native_short_common_word_law ha haε hv hvε hc] with n hAct hLaw
  intro r h G hStrong hGood hNative all os D Γ ε
  obtain ⟨K,law,hK,hPriv,hP,hCont,hWord,hPorts⟩ := hLaw r h hStrong
  refine ⟨K,law,hK,hPriv,hP,hCont,hWord,?_⟩
  intro L w hz x hLive hL hCap hAbsent hSize z X W ν cell
  obtain ⟨y,hy,hTime,hCell⟩ := hAct L w h x hL hCap hGood hNative hAbsent hLive
  let os' := seedDisabledCatalog all G w.triangle
  let ban := nativeLongConeBan os' (conePathCore w.v.val x.val.val)
  let q := nativeTerminalDepth n
  let μ := fun i=>nativeEffectivePortLifeLaw (os:=os') (B:=2*q) ban (q/2-1)
    (nativePathPort (OpenWedgeNativeConeCfg.spoke y) (OpenWedgeNativeConeCfg.rim y) i)
  have hCell' : cell=adjacentOpenPathCovariance μ 1 1 := hCell
  have hFirst : x.val.val 0=w.a.val := x.val.property.1
  have hLast : x.val.val (Fin.last L)=w.c.val := x.val.property.2.1
  have hMissing : conePathClosure x.val.val∉G.toFinset := by
    unfold conePathClosure
    rw [hFirst,hLast]
    exact hAbsent
  have HV := adjacent_open_canonical_valid_iff_live w G x hL
  dsimp only at HV
  have hFace : faceEdges w.triangle=conePathSeed w.v.val x.val.val :=
    (HV.mpr hLive).2.2.2.2.1
  have hRel (i : EffectivePathLifeKey L) (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) :
      |offLifetimeTail (μ i) t-offLifetimeTail (ν i) t|≤ε*offLifetimeTail (ν i) t :=
    (hPorts w.triangle L z X x.property hL hMissing hFace hSize y t ht).1 i
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  letI (i : EffectivePathLifeKey L) : IsProbabilityMeasure (μ i) := by
    unfold μ nativeEffectivePortLifeLaw PriorityClockLaw.clockMeasure
    exact isProbabilityMeasure_map (measurable_effective_port_life_on_block ban _ (q/2-1)).aemeasurable
  letI (e : CutEdge G) : IsProbabilityMeasure (law e) := hP e
  letI (i : EffectivePathLifeKey L) : IsProbabilityMeasure (ν i) := by
    unfold ν
    infer_instance
  have h1 : (1:ℝ)∈Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hε : 0≤ε := by unfold ε; positivity
  rw [hCell']
  exact ⟨fun hSmall=>adjacent_open_packed_covariance_trim_short μ ν h1 h1 hε hSmall hRel,
    adjacent_open_packed_covariance_positive_all_lengths μ ν h1 h1 hε hRel⟩

#print axioms eventually_adjacent_open_canonical_real_short_bills
end
end JSP960.TrueFourCycle
