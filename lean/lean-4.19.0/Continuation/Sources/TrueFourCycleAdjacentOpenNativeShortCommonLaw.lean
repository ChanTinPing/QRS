module

-- Source-only: relative trimmed→common comparison ONLY for short actual open words.
-- The large-length discard uses the separate coarse factorial rows;
-- no sparse relative solver or all-length port convergence is imported.
public import TrueFourCycleAdjacentOpenCanonicalPortField
public import TrueFourCycleAdjacentOpenNativeLifetime
public import TrueFourCycleAdjacentOpenWordLifeChart
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set MeasureTheory Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.FirstMoment JSP960.BookSingleSurvival.PrefixMixture
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 6500000 in
theorem eventually_adjacent_open_native_short_common_word_law
    {a v c : ℝ} (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) (hc : 0≤c) :
    ∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ h : PrefixTrace (lowerCommonSteps n),
      let g := host (physicalCompleteGraph n) h
      degreeGateStrongPrefix n r a (lowerCommonSteps n) g →
      let all := physicalCompleteOffers n
      let os := suffixCatalog all g
      let D := lowerCommonD n
      let Γ := physicalCatalog g os.toFinset (fun _ hq=>suffixCatalog_eligible _ _ _ hq)
      let q := nativeTerminalDepth n
      let d := q/2-1
      ∃ (K : C(ClockWindow,(CutEdge g×CutFace os.toFinset)→ℝ)) (law : CutEdge g→Measure ℝ),
        Tendsto Γ.depthMap atTop (𝓝 K) ∧ EffectiveProxyPrivateData Γ (extendMap K) D ∧
        (∀ e,IsProbabilityMeasure (law e)) ∧ (∀ e,Continuous (offLifetimeTail (law e))) ∧
        (∀ e t,t∈Set.Icc 0 1 → offLifetimeTail (law e) t=Γ.survive (extendMap K) e t) ∧
        ∀ (T : Offer) (L : ℕ) (z : GraphVertex g) (x : AdjacentOpenRealLabels g z.val L),
          let xs := x.val
          (∀ j,z.val≠xs j) → 2≤L →
          conePathClosure xs∉g.toFinset → faceEdges T=conePathSeed z.val xs →
          (L:ℝ)≤c*(1+Real.log (n:ℝ))^2 →
          let os' := seedDisabledCatalog all g T
          let ban := nativeLongConeBan os' (conePathCore z.val xs)
          ∀ y : OpenWedgeNativeConeCfg (Root:=Unit) (g:=conePathClosure xs::g) (os:=os')
            (B:=2*q) (q:=q) (n:=n) (row:=sharedUpperRows n) (v:=z.val) (xs:=xs) (ban:=ban) (κ:=D),
          let W := adjacentOpenLabelsEmbedding g z L x
          let ν := effectiveLabelPathLifetimes W (fun e=>law e.val) (effectiveProxyFullRimLaw g z law)
          let μ := fun j=>nativeEffectivePortLifeLaw (os:=os') (B:=2*q) ban d
            (nativePathPort (OpenWedgeNativeConeCfg.spoke y) (OpenWedgeNativeConeCfg.rim y) j)
          ∀ t∈Set.Icc (0:ℝ) 1,
          (∀ j,|offLifetimeTail (μ j) t-offLifetimeTail (ν j) t|≤
            (61481*((n:ℝ)^(-sharedCutEta/2)/Real.sqrt D))*offLifetimeTail (ν j) t) ∧
          offLifetimeTail (nativeEffectivePortLifeLaw (os:=os') (B:=2*q) ban d y.e₂) t=1 := by
  filter_upwards [eventually_adjacent_open_canonical_ports_same_field ha haε hv hvε hc,
    eventually_ge_atTop (12:ℕ)] with n hN hn
  intro r h g hg all os D Γ q d
  obtain ⟨K,hK,hPriv,hCut⟩ := hN r h hg
  have hD : 0<D :=
    zero_lt_one.trans_le (native_moving_stripe_pointwise n hn (lowerCommonSteps n) le_rfl).1
  obtain ⟨law,hProb,hCont,hEq⟩ := adjacent_private_limit_lifetime_family Γ (extendMap K) hD hPriv
  refine ⟨K,law,hK,hPriv,hProb,hCont,hEq,?_⟩
  intro T L z x xs hAvoid hL hf hT hSize os' ban y W ν μ t ht
  obtain ⟨hReal,hDummy⟩ := hCut T L z.val xs hAvoid hL hf hT hSize y t ht
  refine ⟨?_,hDummy⟩
  intro j
  obtain ⟨e,he,hrel⟩ := hReal j
  have hPort : adjacentOpenNamedPort x j=e := by
    apply Subtype.ext
    exact (show (adjacentOpenNamedPort x j).val=
        (nativePathPort (OpenWedgeNativeConeCfg.spoke y) (OpenWedgeNativeConeCfg.rim y) j).val from
      by cases j <;> rfl).trans he
  have hNlaw : ν j=law e := (adjacent_open_named_port_is_word_law z x law j).trans (congrArg law hPort)
  rw [hNlaw,hEq _ t ht]
  have hm : 0<Γ.survive (extendMap K) e t :=
    (effective_proxy_private_physical_bounds Γ _ hD hPriv t ht e).1
  change |offLifetimeTail (μ j) t/Γ.survive (extendMap K) e t-1|≤_ at hrel
  rw [←div_self hm.ne',←sub_div,abs_div,abs_of_pos hm] at hrel
  exact (div_le_iff₀ hm).mp hrel

#print axioms eventually_adjacent_open_native_short_common_word_law
end
end JSP960.TrueFourCycle
