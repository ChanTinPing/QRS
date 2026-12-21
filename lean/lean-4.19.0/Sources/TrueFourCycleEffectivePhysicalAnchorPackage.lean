module

public import TrueFourCycleEffectivePhysicalAnchorUnsigned
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Real Finset Filter Set
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 1300000 in
theorem effective_native_anchor_operator_package {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) :
    ∃ J K : ℕ, ∀ᶠ N : ℕ in atTop,∀ r i : ℕ,∀ g, degreeGateStrongPrefix N r a i g →
      let h := sharedBFLD N i
      let T := liveProposals (physicalCompleteOffers N) g
      let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
      let C := physicalCatalog g T hw
      ∃ (τ : CutFace T) (M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T))),
        Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M) ∧
        ∀ (u : GraphVertex g),
          let θ := fun e=>effectiveCavityPhaseRatio C τ M h (degreeGateNormHorizon h) e
          let W := fun t=>effectiveWeightedLink (effectivePhysicalLink g u h) (effectivePhysicalArrivalRatio g u θ t)
            (effectivePhysicalRimRatio g u θ t)
          (∀ right α β, 0≤α → α≤β → β≤degreeGateNormHorizon h →
            effectiveTwoMarginals
              (effectiveOrderedEvolution right α (fun t=>effectiveMatrixCLM (I:=effectivePhysicalSpoke g u) (W t)) β)
              (2*(J:ℝ)*(1+20*Real.log N)^J+2)) ∧
          (∀ (ts : List ℝ) (x y : effectivePhysicalSpoke g u), ts.length=K →
            |(ts.map W).prod x y| ≤ (1+(K:ℝ)*10^K)*(Fintype.card (effectivePhysicalSpoke g u):ℝ)⁻¹) ∧
          (∀ t x y, |W t x y|≤4/h) ∧
          ∀ α S : ℝ, 0≤S → S≤degreeGateNormHorizon h → ∀ B : ℕ,
          (∀ x,rowAbs (effectivePositivePhaseArmSum (fun t=>W (α+t)) S B) x≤2*Real.exp S) ∧
            ∀ y,columnAbs (effectivePositivePhaseArmSum (fun t=>W (α+t)) S B) y≤2*Real.exp S := by
  obtain ⟨J,K,hJ⟩ := effective_native_anchor_joint_inverse_flat_and_signed ha haε hv hvε
  have hU := effective_native_anchor_unsigned_shifted ha haε hv hvε
  refine ⟨J,K,?_⟩
  filter_upwards [hJ,hU,eventually_ge_atTop (12:ℕ)] with N hJN hUN hN
  intro r i g hg h T hw C
  obtain ⟨τ,M,hM,hUse⟩ := hJN r i g hg
  obtain ⟨σ,P,hP,hAbs⟩ := hUN r i g hg
  have hh : 0<h := zero_lt_one.trans_le (native_moving_stripe_pointwise N hN i hg.1.1.1.1).1
  have hEq : (fun e=>effectiveCavityPhaseRatio C τ M h (degreeGateNormHorizon h) e) =
      (fun e=>effectiveCavityPhaseRatio C σ P h (degreeGateNormHorizon h) e) := by
    funext e t
    exact effective_cavity_phase_profile_unique C τ σ M P hM hP hh e t
  refine ⟨τ,M,hM,?_⟩
  intro u θ W
  refine ⟨(hUse u).1,(hUse u).2,?_⟩
  unfold W θ
  rw [hEq]
  exact hAbs u

#print axioms effective_native_anchor_operator_package
end
end JSP960.TrueFourCycle
