module

-- Source-only: actual selected native open cfg on each supported oriented wedge cell.
public import TrueFourCycleAdjacentOpenCanonicalSupport
public import TrueFourCycleOpenWedgeCanonicalConfig
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter MeasureTheory Set Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open scoped Classical BigOperators Topology
noncomputable section

set_option maxHeartbeats 7500000 in
/-- The ordinary native cfg exists on *every* genuinely induced open
word on the same accepted prefix. The configured packed law is the one
used by the relative sparse-cut theorem, so the two witnesses can be
chosen simultaneously without changing a physical resource. -/
theorem eventually_adjacent_open_live_cell_literal_active :
    ∀ᶠ n : ℕ in atTop,∀ L:ℕ,∀ w : AdjacentWedgeKey n,∀ h : PrefixTrace (lowerCommonSteps n),
      ∀ x : ValidAnchoredInitialLink n L w.v.val w.a.val w.c.val,
      let G := host (physicalCompleteGraph n) h
      let xs := x.val.val
      let q := nativeTerminalDepth n
      2≤L → 4*L≤q →
      traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h →
      NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) G →
      edge w.a.val w.c.val∉G.toFinset → adjacentLiteralOpenCellLive G w.v.val xs →
      let os := seedDisabledCatalog (physicalCompleteOffers n) G w.triangle
      let ban := nativeLongConeBan os (conePathCore w.v.val xs)
      ∃ y : OpenWedgeNativeConeCfg (Root:=Unit) (g:=conePathClosure xs::G)
        (os:=os) (B:=2*q) (q:=q) (n:=n) (row:=sharedUpperRows n) (v:=w.v.val) (xs:=xs)
        (ban:=ban) (κ:=lowerCommonD n),
        canonicalNativeOpenWedgeOrdinaryCfg n w.triangle L w.v.val xs (fun _=>1) h=some y ∧
        y.t=(fun _=>1) ∧
        let ν := fun i=>nativeEffectivePortLifeLaw (os:=os) (B:=2*q) ban (q/2-1)
          (nativePathPort (OpenWedgeNativeConeCfg.spoke y) (OpenWedgeNativeConeCfg.rim y) i)
        let P := (Measure.pi (fun _ : Fin L=>clockMeasure)).prod (Measure.pi ν)
        nativeOpenWedgeCanonicalEffectiveCell n w.triangle w.v.val xs w.roots (fun _=>1) h =
          (∫ z,effectivePathLeftRead 1 z*effectivePathRightRead 1 z ∂P) -
          (∫ z,effectivePathLeftRead 1 z ∂P)*(∫ z,effectivePathRightRead 1 z ∂P) := by
  filter_upwards [eventually_canonical_native_open_wedge_ordinary_cfg_actual] with n hCfg
  intro L w h x G xs q hL hCap hGood hNative hAbsent hLive os ban
  have hFirst : xs 0=w.a.val := x.val.property.1
  have hLast : xs (Fin.last L)=w.c.val := x.val.property.2.1
  have hMissing : conePathClosure xs∉G.toFinset := by
    unfold conePathClosure
    rw [hFirst,hLast]
    exact hAbsent
  have H := adjacent_open_canonical_valid_iff_live w G x hL
  dsimp only at H
  obtain ⟨hElig,hValid⟩ := H.mpr hLive
  obtain ⟨y,hy,hT⟩ := hCfg w.triangle L w.v.val xs (fun _=>1) h hL x.property
    x.val.property.2.2 hNative hMissing hValid.2.2.2.1 hLive.2.2
  refine ⟨y,hy,hT,?_⟩
  exact adjacent_open_canonical_cell_is_active n w.triangle w.v.val xs w.roots (fun _=>1) h
    hGood hMissing hElig hValid hCap (by norm_num) y hy hT

#print axioms eventually_adjacent_open_live_cell_literal_active
end
end JSP960.TrueFourCycle
