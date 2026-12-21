module

public import TrueFourCycleEffectiveSignedResourceProxyPathSeedDisabledSameField
public import TrueFourCycleEffectiveSignedResourceProxyPathConeBanSize
public import TrueFourCycleEffectiveSignedResourceProxyPathOperatorSameField
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Finset Filter Set MeasureTheory JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.FirstMoment
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 7000000 in
/-- Common relative law for every literal canonical cone on one true
accepted host, after the positive named-length cutoff. The same K
is retained through every seed, orientation, path and both active
and neutral horizons. Its field is identified separately with the
signed operator by the exact cofinal-shift theorem. -/
theorem effective_proxy_canonical_cone_ports_same_field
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
      ∃ K : C(ClockWindow,(CutEdge g×CutFace os.toFinset)→ℝ),
        Tendsto Γ.depthMap atTop (𝓝 K) ∧ EffectiveProxyPrivateData Γ (extendMap K) D ∧
        ∀ (T : Offer) (L z : ℕ) (xs : Fin (L+1)↪ℕ) (t : Fin 3→ℝ),
          (L:ℝ)+1≤c*(1+Real.log (n:ℝ))^2 →
          let os' := seedDisabledCatalog all g T
          let ban := nativeLongConeBan os' (conePathCore z xs)
          ∀ y,canonicalNativeLongOrdinaryCfg n T L z xs t h=some y →
          ∀ (e : HostEdge g) (s : ℝ),s ∈ Set.Icc (0 : ℝ) 1 →
          |offLifetimeTail (nativeEffectivePortLifeLaw (os:=os') (B:=2*q) ban d e) s/
            Γ.survive (extendMap K) e s-1|≤61481*((n:ℝ)^(-sharedCutEta/2)/Real.sqrt D) := by
  filter_upwards [effective_proxy_seed_disabled_same_field_relative ha haε hv hvε hc] with n hN
  intro r h g hg all os D Γ q d
  obtain ⟨K,hK,hPriv,hRel⟩:=hN r g hg
  refine ⟨K,hK,hPriv,?_⟩
  intro T L z xs t hLength os' ban y _
  have hSub : ban⊆os'.toFinset := fun U hU=>(mem_filter.mp hU).1
  have hB := effective_proxy_cone_total_ban_size y hSub T
  exact hRel T ban (hB.trans hLength)

#print axioms effective_proxy_canonical_cone_ports_same_field
end
end JSP960.TrueFourCycle
