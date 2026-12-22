module

public import TrueFourCycleEffectiveSignedResourceProxyTetraSuffixPrivateBand
public import TrueFourCycleEffectiveRelativeCorePortTailDivide
public import TrueFourCycleEffectiveRelativeCoreLifeRelative
public import TrueFourCycleEffectiveSignedResourceProxyTetraPortBandArithmetic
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

set_option maxHeartbeats 5500000 in
/-- Sharp upper port band at the actual shared thin cutoff, for the
literal full suffix after banning O(log² n) marked offers. Only the
previously checked half-depth is used, not a full loss comparison. -/
theorem effective_proxy_full_suffix_port_band_at_cut
    {a v c : ℝ} (ha : 0 < a) (haε : a/4 ≤ 2*sharedCutEta) (hv : 0 < v)
    (hvε : v ≤ canonicalBFLGamma/10000) (hc : 0 ≤ c) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,∀ g,degreeGateStrongPrefix n r a (lowerCommonSteps n) g →
      let os := suffixCatalog (physicalCompleteOffers n) g
      let D := lowerCommonD n
      ∀ (B : Finset Offer), (B.card:ℝ) ≤ c*(1+Real.log (n:ℝ))^2 →
      ∀ (L d : ℕ), d ≤ L → nativeTerminalDepth n/2 ≤ d+1 →
      ∀ (e : HostEdge g) (t : ℝ), t∈Set.Icc 0 1 →
        0 < offLifetimeTail (nativeEffectivePortLifeLaw (os:=os) (B:=L) B d e) t ∧
        offLifetimeTail (nativeEffectivePortLifeLaw (os:=os) (B:=L) B d e) t ≤ 2*effectiveProxySafeProfile D t := by
  have hη : 0 < sharedCutEta/2 := by norm_num [sharedCutEta]
  have hLim : Tendsto (fun n : ℕ => (61481:ℝ)*(n:ℝ)^(-(sharedCutEta/2))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using (((tendsto_rpow_neg_atTop hη).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (61481:ℝ))
  have hSmall := hLim.eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1/4))
  filter_upwards [effective_core_native_outside_cut ha haε hv hvε hc 2,
    effective_proxy_suffix_private_band ha haε hv hvε,effective_core_positive_port_tail_budget,
    eventually_ge_atTop (12:ℕ),hSmall] with n hOut hBand hBudget hn hSmall'
  intro r g hg os D B hB L d hd hd' e t ht
  obtain ⟨K,hK,hOutK⟩ := hOut r g hg B hB
  have hPriv := hBand r (lowerCommonSteps n) g hg K hK
  have hRow := native_moving_stripe_pointwise n hn (lowerCommonSteps n) le_rfl
  have hD₁ : 1 ≤ D := hRow.1
  have hD₂ : D ≤ (n:ℝ) := hRow.2.1
  have hD : 0 < D := zero_lt_one.trans_le hD₁
  obtain ⟨u,hu,rfl⟩ := effective_proxy_phase_surj hD ht
  have H := hOutK L (d+1) (Or.inr (by omega)) hd' e u hu
  let Γ := physicalCatalog g os.toFinset (fun _ hq=>suffixCatalog_eligible _ _ _ hq)
  let m := Γ.survive (extendMap K) e (effectiveLinkPhysicalTime D u)
  let ε := (n:ℝ)^(-sharedCutEta/2)/Real.sqrt D
  have hv' : EffectiveProxyPrivateData Γ (extendMap K) D := hPriv
  have hm : Real.exp (-u)/2 ≤ m ∧ m ≤ (5/4)*Real.exp (-u) :=
    ⟨(hv'.bounds u hu e).1,(hv'.bounds u hu e).2.1⟩
  have hm0 : 0 < m := (by positivity : 0 < Real.exp (-u)/2).trans_le hm.1
  have ha' : (n:ℝ)^(-2:ℝ) ≤ ε*m := hBudget hD₁ hD₂ hu.2 hm.1
  have hrel := effective_core_native_port_life_relative B d e (ht.2.trans_lt (by norm_num))
    hm0 ha' H
  have hε : 61481*ε ≤ 1/4 := by
    have hx : 1 ≤ Real.sqrt D := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hD₁
    unfold ε
    exact (mul_le_mul_of_nonneg_left (div_le_self (Real.rpow_nonneg (Nat.cast_nonneg _) _) hx)
      (by norm_num)).trans (by simpa only [neg_div] using hSmall')
  rw [effective_proxy_safe_profile_phase hD hu.1]
  exact effective_tetra_port_band_of_relative (Real.exp_pos _) hε hm hrel

#print axioms effective_proxy_full_suffix_port_band_at_cut
end
end JSP960.TrueFourCycle

