module

-- Source only. Positive comparison on the literal open effective cell
-- before the log-square cutoff. The fake passive edge costs exactly 1.
public import TrueFourCycleAdjacentOpenLiteralCoarsePorts
public import TrueFourCycleAdjacentOpenCanonicalActiveRoster
public import TrueFourCycleEffectiveSignedResourceProxyPathCoarseCovarianceDominance
public import TrueFourCycleEffectiveSignedResourceProxyPathHomogeneousLife
public import BookPrivateCavityUnitSupport
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set Finset MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.Actual
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 6000000 in
theorem eventually_adjacent_open_literal_coarse_cell :
    ∀ᶠ n : ℕ in atTop,∀ (L : ℕ) (w : AdjacentWedgeKey n)
      (h : PrefixTrace (lowerCommonSteps n))
      (x : ValidAnchoredInitialLink n L w.v.val w.a.val w.c.val),
      let G := host (physicalCompleteGraph n) h
      let xs := x.val.val
      let D := lowerCommonD n
      2≤L → 4*L≤nativeTerminalDepth n → 0<D →
      traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h →
      NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) G →
      edge w.a.val w.c.val∉G.toFinset →
      adjacentLiteralOpenCellLive G w.v.val xs →
      let b := fun _ : EffectivePathLifeKey L=>effectiveProxyHomogeneousLife D
      let μ := fun _ : Fin L=>clockMeasure
      let C := (2:ℝ)^(Fintype.card (EffectivePathLifeKey L))
      |nativeOpenWedgeCanonicalEffectiveCell n w.triangle w.v.val xs w.roots (fun _=>1) h|≤
        C*effectiveProxyPositiveMainBill μ b 1 1+C^2*effectiveProxyIndepOverlapBill μ b 1 1 := by
  filter_upwards [eventually_adjacent_open_live_cell_literal_active,
    eventually_adjacent_open_literal_coarse_ports] with n hAct hCoarse
  intro L w h x G xs D hL hCap hD hG hNative hMissing hLive b μ C
  obtain ⟨y,_,_,hCell⟩ := hAct L w h x hL hCap hG hNative hMissing hLive
  let q := nativeTerminalDepth n
  let d := q/2-1
  let os := seedDisabledCatalog (physicalCompleteOffers n) G w.triangle
  let ban := nativeLongConeBan os (conePathCore w.v.val xs)
  let ν (j : EffectivePathLifeKey L) := nativeEffectivePortLifeLaw (os:=os) (B:=2*q) ban d
    (nativePathPort (OpenWedgeNativeConeCfg.spoke y) (OpenWedgeNativeConeCfg.rim y) j)
  have hF : conePathClosure xs∉G.toFinset := by
    unfold conePathClosure
    rw [show xs 0=w.a.val from x.val.property.1,show xs (Fin.last L)=w.c.val from x.val.property.2.1]
    exact hMissing
  have hV := adjacent_open_canonical_valid_iff_live w G x hL
  dsimp only at hV
  have hT : faceEdges w.triangle=conePathSeed w.v.val xs :=
    (hV.mpr hLive).2.2.2.2.1
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  letI : ∀ j,IsProbabilityMeasure (μ j) := fun _=>by unfold μ;infer_instance
  letI : ∀ i,IsProbabilityMeasure (b i) := fun _=>by unfold b;infer_instance
  letI : ∀ i,IsProbabilityMeasure (ν i) := fun i=>native_effective_port_life_probability _ _ _
  have hM : ∀ᵐ z ∂Measure.pi μ,∀ j,z j∈Set.Icc (0:ℝ) 1 :=
    (iid_clock_coordinates_unit (I:=Fin L)).mono (fun _ hw j=>⟨(hw j).1.le,(hw j).2⟩)
  have hν (i : EffectivePathLifeKey L) (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) :
      offLifetimeTail (ν i) t≤2*offLifetimeTail (b i) t := by
    rw [show offLifetimeTail (b i) t=effectiveProxySafeProfile D t from
      effective_proxy_homogeneous_life_tail hD t]
    have H := (hCoarse G hNative w.triangle L w.v.val xs x.property hL hF hT y t ht).1 i
    simpa only [ν,D,effectiveProxySafeProfile,max_eq_right ht.1,effectiveLinkPhysicalProfile,
      benchmark,one_div] using H
  have h1 : (1:ℝ)∈Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hCov := effective_proxy_coarse_covariance_positive_dominance μ ν b
    (by norm_num : (1:ℝ)≤2) hν hM h1 h1
  have hC : nativeOpenWedgeCanonicalEffectiveCell n w.triangle w.v.val xs w.roots (fun _=>1) h =
      effectiveProxyPathCovariance μ ν 1 1 := hCell
  rw [hC]
  exact hCov

#print axioms eventually_adjacent_open_literal_coarse_cell
end
end JSP960.TrueFourCycle
