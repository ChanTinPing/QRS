module

public import TrueFourCycleEffectiveSignedResourceProxyPathFullSuffixSameField
public import TrueFourCycleNativeConeSparseBanPortRebase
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

set_option maxHeartbeats 4500000 in
/-- Exact list-order rebase to the seed-disabled catalogue, after
choosing the one common actual private field. Its clock occurrence
indexing and the q/2 half-depth are unchanged. -/
theorem effective_proxy_seed_disabled_same_field_relative
    {a v c : ℝ} (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) (hc : 0≤c) :
    ∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ g,degreeGateStrongPrefix n r a (lowerCommonSteps n) g →
      let all := physicalCompleteOffers n
      let os := suffixCatalog all g
      let D := lowerCommonD n
      let Γ := physicalCatalog g os.toFinset (fun _ hq=>suffixCatalog_eligible _ _ _ hq)
      let q := nativeTerminalDepth n
      let d := q/2-1
      ∃ K : C(ClockWindow,(CutEdge g×CutFace os.toFinset)→ℝ),
        Tendsto Γ.depthMap atTop (𝓝 K) ∧ EffectiveProxyPrivateData Γ (extendMap K) D ∧
        ∀ (T : Offer) (ban : Finset Offer),
          ((({T}:Finset Offer)∪ban).card:ℝ)≤c*(1+Real.log (n:ℝ))^2 →
          ∀ (e : HostEdge g) (t : ℝ),t ∈ Set.Icc (0 : ℝ) 1 →
          |offLifetimeTail (nativeEffectivePortLifeLaw
              (os:=seedDisabledCatalog all g T) (B:=2*q) ban d e) t/
            Γ.survive (extendMap K) e t-1|≤
              61481*((n:ℝ)^(-sharedCutEta/2)/Real.sqrt D) := by
  filter_upwards [effective_proxy_full_suffix_same_field_relative ha haε hv hvε hc]
    with n hF
  intro r g hg all os D Γ q d
  obtain ⟨K,hK,hPriv,hRel⟩:=hF r g hg
  refine ⟨K,hK,hPriv,?_⟩
  intro T ban hB e t ht
  let B := ({T}:Finset Offer)∪ban
  have hDepth : q/2≤d+1 := by unfold d;omega
  have hBudget : d≤2*q := by unfold d;omega
  have ht' : t<2 := ht.2.trans_lt (by norm_num)
  have H := hRel B hB (2*q) d hBudget hDepth e t ht
  have hEq : offLifetimeTail (nativeEffectivePortLifeLaw
      (os:=seedDisabledCatalog all g T) (B:=2*q) ban d e) t =
      offLifetimeTail (nativeEffectivePortLifeLaw (os:=os) (B:=2*q) B d e) t := by
    rw [effective_core_native_port_life_tail_exact ban d e ht',
      effective_core_native_port_life_tail_exact B d e ht']
    exact native_seed_disabled_outside_call_mass_eq_full_ban all T ban (2*q) (d+1) e t
  rwa [hEq]

#print axioms effective_proxy_seed_disabled_same_field_relative
end
end JSP960.TrueFourCycle
