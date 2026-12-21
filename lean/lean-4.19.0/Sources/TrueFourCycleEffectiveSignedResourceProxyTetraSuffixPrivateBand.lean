module

public import TrueFourCycleEffectiveSignedResourceProxyAcceptPrivate
public import TrueFourCycleEffectiveRelativeCoreActualBand
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Finset Filter Set MeasureTheory JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.FirstMoment
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 3500000 in
theorem effective_proxy_suffix_private_band {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) :
    ∀ᶠ N : ℕ in atTop, ∀ r i : ℕ, ∀ g, degreeGateStrongPrefix N r a i g →
      let D := sharedBFLD N i
      let os := suffixCatalog (physicalCompleteOffers N) g
      let hw : ∀ q∈os.toFinset,Eligible g q := fun q hq=>suffixCatalog_eligible _ _ q hq
      let C := physicalCatalog g os.toFinset hw
      ∀ (K : C(ClockWindow,(CutEdge g×CutFace os.toFinset)→ℝ)),
        Tendsto C.depthMap atTop (𝓝 K) →
        EffectiveProxyPrivateData C (extendMap K) D := by
  filter_upwards [effective_proxy_accepted_private_data ha haε hv hvε] with N hP
  intro r i g hg D os hw C
  let T := liveProposals (physicalCompleteOffers N) g
  have H (Q : Finset Offer) (hq : Q=T) (hQ : ∀ q∈Q,Eligible g q) :
      let P := physicalCatalog g Q hQ
      ∀ (K : C(ClockWindow,(CutEdge g×CutFace Q)→ℝ)),
        Tendsto P.depthMap atTop (𝓝 K) → EffectiveProxyPrivateData P (extendMap K) D := by
    subst Q
    intro P K hK
    obtain ⟨K',hK',hPriv⟩ := hP r i g hg
    have heq : K'=K := tendsto_nhds_unique hK' hK
    exact heq ▸ hPriv
  exact H os.toFinset (by simp [os,T,suffixCatalog]) hw

#print axioms effective_proxy_suffix_private_band
end
end JSP960.TrueFourCycle

