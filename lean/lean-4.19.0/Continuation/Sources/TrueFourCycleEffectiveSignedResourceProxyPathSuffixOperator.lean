module

public import TrueFourCycleEffectiveSignedResourceProxyPathOperatorSameField
public import TrueFourCycleEffectivePhysicalAnchorPackage
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Real Finset Filter Set
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.FirstMoment
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open scoped Classical Topology BigOperators
noncomputable section

def EffectiveProxyPhysicalOperatorPackage (g : Graph) (D : ℝ) (N J K : ℕ)
    (θ : CutEdge g→ℝ→ℝ) : Prop :=
  ∀ (u : GraphVertex g),
    let W := fun t=>effectiveWeightedLink (effectivePhysicalLink g u D)
      (effectivePhysicalArrivalRatio g u θ t) (effectivePhysicalRimRatio g u θ t)
    (∀ right α β,0≤α → α≤β → β≤degreeGateNormHorizon D →
      effectiveTwoMarginals
        (effectiveOrderedEvolution right α
          (fun t=>effectiveMatrixCLM (I:=effectivePhysicalSpoke g u) (W t)) β)
        (2*(J:ℝ)*(1+20*Real.log N)^J+2)) ∧
    (∀ (ts : List ℝ) (x y : effectivePhysicalSpoke g u),ts.length=K →
      |(ts.map W).prod x y|≤(1+(K:ℝ)*10^K)*(Fintype.card (effectivePhysicalSpoke g u):ℝ)⁻¹) ∧
    (∀ t x y,|W t x y|≤4/D) ∧
    ∀ α S : ℝ,0≤S→S≤degreeGateNormHorizon D→∀ B : ℕ,
      (∀ x,rowAbs (effectivePositivePhaseArmSum (fun t=>W (α+t)) S B) x≤2*Real.exp S) ∧
      ∀ y,columnAbs (effectivePositivePhaseArmSum (fun t=>W (α+t)) S B) y≤2*Real.exp S

/-- Transport the actual operator norms on the true stopped host from
the complete eligible finset to the full suffix list's exact finset.
The difference is only the typed roster representation; no edge is
inserted or removed. -/
theorem effective_proxy_suffix_operator_package {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) :
    ∃ J K : ℕ,∀ᶠ N : ℕ in atTop,∀ r : ℕ,∀ g,
      degreeGateStrongPrefix N r a (lowerCommonSteps N) g →
      let D := lowerCommonD N
      let os := suffixCatalog (physicalCompleteOffers N) g
      let Γ := physicalCatalog g os.toFinset (fun _ hq=>suffixCatalog_eligible _ _ _ hq)
      ∃ (τ : CutFace os.toFinset) (M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g)
        (CutFace os.toFinset))),
        Tendsto (Γ.degreeGateParameterContinuousDepth τ) atTop (𝓝 M) ∧
        EffectiveProxyPhysicalOperatorPackage g D N J K
          (fun e=>effectiveCavityPhaseRatio Γ τ M D (degreeGateNormHorizon D) e) := by
  obtain ⟨J,K,hO⟩:=effective_native_anchor_operator_package ha haε hv hvε
  refine ⟨J,K,?_⟩
  filter_upwards [hO] with N hN
  intro r g hg D os Γ
  let T := liveProposals (physicalCompleteOffers N) g
  have hD : D=sharedBFLD N (lowerCommonSteps N) := by
    unfold D
    rw [lowerCommonD_matches_wheelDensity,wheel_completeMass_choose]
    rfl
  have hTrans (Q : Finset Offer) (hQ : Q=T) (hElig : ∀ q∈Q,Eligible g q) :
      let A := physicalCatalog g Q hElig
      ∃ (τ : CutFace Q) (M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace Q))),
        Tendsto (A.degreeGateParameterContinuousDepth τ) atTop (𝓝 M) ∧
        EffectiveProxyPhysicalOperatorPackage g D N J K
          (fun e=>effectiveCavityPhaseRatio A τ M D (degreeGateNormHorizon D) e) := by
    subst Q
    intro A
    obtain ⟨τ,M,hM,hUse⟩:=hN r (lowerCommonSteps N) g hg
    refine ⟨τ,M,hM,?_⟩
    rw [hD]
    intro u
    exact ⟨(hUse u).1,(hUse u).2.1,(hUse u).2.2.1,(hUse u).2.2.2⟩
  exact hTrans os.toFinset (by simp [os,T,suffixCatalog]) (fun _ hq=>suffixCatalog_eligible _ _ _ hq)

#print axioms effective_proxy_suffix_operator_package
end
end JSP960.TrueFourCycle
