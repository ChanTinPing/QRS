module

public import TrueFourCycleEffectiveSignedResourceProxyAcceptPrivate
public import TrueFourCycleEffectiveSignedResourceProxyCutoffNumbers
public import TrueFourCycleEffectiveSignedResourceProxyNativeClosure
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Filter Set JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 3900000 in
/-- At the actual accepted guarded cut, the local effective source
envelopes imply the existence of (14), with no private-profile or
bootstrap hypothesis. The effective source envelope is still explicit. -/
theorem effective_proxy_accepted_full_window {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v) (hvε : v≤canonicalBFLGamma/10000) :
    ∀ᶠ N : ℕ in atTop,∀ r i : ℕ,∀ g,degreeGateStrongPrefix N r a i g →
      let D := sharedBFLD N i
      let T := liveProposals (physicalCompleteOffers N) g
      let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
      let Γ := physicalCatalog g T hw
      ∃ K : C(ClockWindow,(CutEdge g×CutFace T)→ℝ), Tendsto Γ.depthMap atTop (𝓝 K) ∧
        ∀ (Ψ : ℝ→ℝ→CutEdge g→CutFace T→ℝ) (C₀ : ℝ→CutEdge g→CutFace T→ℝ) (p : ℝ),
          0≤p → p≤(N:ℝ)^v → EffectiveProxyLocalSource Γ D p Ψ C₀ →
          let hit := extendMap K
          let P := effectiveProxyMixedSource Ψ
          let H := effectiveProxyNeutralSource C₀
          let V := fun t e q=>Ψ t t e q
          let ρ := D^(-(1/4):ℝ)
          ∃ x : ℝ→EffectiveProxyState (CutEdge g) (CutFace T), x 0=(fun _=>1,fun _ _=>0) ∧
            ContinuousOn x (Set.Icc 0 1) ∧
            (∀ t∈Set.Ioo 0 1,HasDerivAt x (effectiveProxyHistoryMask Γ.offers
              (effectiveProxyOrdinaryField Γ.offers Γ.left Γ.right P H V C₀ t (x t))) t) ∧
            (∀ t∈Set.Icc 0 1,
              max ‖effectiveProxyNativeZ Γ hit (x t) t‖ ‖effectiveProxyNativeG Γ hit (x t) t‖≤ρ/2 ∧
              ∀ e q,0≤effectiveProxyOrdinaryOmitted P H t (x t) e q ∧
                effectiveProxyOrdinaryOmitted P H t (x t) e q≤2*effectiveLinkPhysicalProfile D t) ∧
            ∀ u∈Set.Icc 0 (degreeGateNormHorizon D),let t := effectiveLinkPhysicalTime D u
              ‖effectiveProxyNativeZ Γ hit (x t) t‖≤(12*p/D^2)*Real.exp (3*u) ∧
              ∀ e q, |effectiveProxyOrdinaryOmitted P H t (x t) e q/Γ.omit hit e q t-1|
                ≤(13*p/D^2)*Real.exp (3*u) := by
  filter_upwards [effective_proxy_accepted_private_data ha haε hv hvε,
    effective_proxy_cutoff_numbers hv hvε] with N hh hN
  intro r i g hg D T hw Γ
  obtain ⟨K,hK,hPriv⟩ := hh r i g hg
  have hi : i≤lowerCommonSteps N := hg.1.1.1.1
  obtain ⟨hD,hρ,hρs,hMargin⟩ := hN i hi
  refine ⟨K,hK,?_⟩
  intro Ψ C p hp hpN hSrc
  exact effective_proxy_full_native_window Γ (extendMap K) Ψ C hD hp hρ hρs
    ((mul_le_mul_of_nonneg_left hpN (by norm_num)).trans hMargin) hPriv hSrc

#print axioms effective_proxy_accepted_full_window
end
end JSP960.TrueFourCycle
