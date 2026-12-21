module

public import TrueFourCycleEffectiveSignedResourceProxyFullSuffixPortBand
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

set_option maxHeartbeats 6500000 in
/-- All polylogarithmic native core bans share one actual full-suffix
private field, by uniqueness of the same depth-map limit. Retain the
relative error to that field, not merely separate upper bands by Q. -/
theorem effective_proxy_full_suffix_same_field_relative
    {a v c : ℝ} (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) (hc : 0≤c) :
    ∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ g,degreeGateStrongPrefix n r a (lowerCommonSteps n) g →
      let os := suffixCatalog (physicalCompleteOffers n) g
      let D := lowerCommonD n
      let Γ := physicalCatalog g os.toFinset (fun _ hq=>suffixCatalog_eligible _ _ _ hq)
      ∃ K : C(ClockWindow,(CutEdge g×CutFace os.toFinset)→ℝ),
        Tendsto Γ.depthMap atTop (𝓝 K) ∧
        EffectiveProxyPrivateData Γ (extendMap K) D ∧
        ∀ B : Finset Offer,(B.card:ℝ)≤c*(1+Real.log (n:ℝ))^2 →
        ∀ (L d : ℕ),d≤L → nativeTerminalDepth n/2≤d+1 →
        ∀ (e : HostEdge g) (t : ℝ), t ∈ Set.Icc (0:ℝ) 1 →
          |offLifetimeTail (nativeEffectivePortLifeLaw (os:=os) (B:=L) B d e) t/
              Γ.survive (extendMap K) e t-1|≤
            61481*((n:ℝ)^(-sharedCutEta/2)/Real.sqrt D) := by
  filter_upwards [effective_core_native_outside_cut ha haε hv hvε hc 2,
    effective_proxy_suffix_private_band ha haε hv hvε,effective_core_positive_port_tail_budget,
    eventually_ge_atTop (12:ℕ)] with n hOut hBand hBudget hn
  intro r g hg os D Γ
  obtain ⟨K,hK,_⟩ := hOut r g hg ∅ (by simpa using (show 0≤c*(1+Real.log (n:ℝ))^2 by positivity))
  have hPriv : EffectiveProxyPrivateData Γ (extendMap K) D :=
    hBand r (lowerCommonSteps n) g hg K hK
  refine ⟨K,hK,hPriv,?_⟩
  intro B hB L d hd hd' e t ht
  obtain ⟨K',hK',hOutK⟩ := hOut r g hg B hB
  have hSame : K'=K := tendsto_nhds_unique hK' hK
  subst K'
  have hRow := native_moving_stripe_pointwise n hn (lowerCommonSteps n) le_rfl
  have hD₁ : 1≤D := hRow.1
  have hD₂ : D≤(n:ℝ) := hRow.2.1
  have hD : 0<D := zero_lt_one.trans_le hD₁
  obtain ⟨u,hu,rfl⟩ := effective_proxy_phase_surj hD ht
  have H := hOutK L (d+1) (Or.inr (by omega)) hd' e u hu
  let m := Γ.survive (extendMap K) e (effectiveLinkPhysicalTime D u)
  let ε := (n:ℝ)^(-sharedCutEta/2)/Real.sqrt D
  have hm : Real.exp (-u) / 2 ≤ m := (hPriv.bounds u hu e).1
  have hm0 : 0 < m := (by positivity : 0<Real.exp (-u)/2).trans_le hm
  have ha' : (n:ℝ)^(-2:ℝ)≤ε*m := hBudget hD₁ hD₂ hu.2 hm
  exact effective_core_native_port_life_relative B d e (ht.2.trans_lt (by norm_num)) hm0 ha' H

#print axioms effective_proxy_full_suffix_same_field_relative
end
end JSP960.TrueFourCycle
