module

public import TrueFourCycleEffectiveSignedPrefixNativeEventually
public import TrueFourCycleEffectiveSignedPrefixNativeRight
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset Filter
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Classical BigOperators Topology
noncomputable section

set_option maxHeartbeats 1600000 in
theorem effective_native_both_closing_eventually {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) :
    ∃ J k : ℕ, ∀ᶠ N : ℕ in atTop, ∀ r i : ℕ, ∀ g, degreeGateStrongPrefix N r a i g →
      let h := sharedBFLD N i
      let T := liveProposals (physicalCompleteOffers N) g
      let hw : ∀ p∈T,Eligible g p := fun _ hp=>(mem_filter.mp hp).2
      let C := physicalCatalog g T hw
      ∃ (τ : CutFace T) (M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T))),
        Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M) ∧
        ∀ (u : GraphVertex g) (right : Bool),∀ α β, 0≤α → α≤β → β≤degreeGateNormHorizon h →
        ∀ (H : Matrix (effectivePhysicalSpoke g u) (effectivePhysicalSpoke g u) ℝ)
          (Q : ℝ), 0≤Q → (∀ j, (if right then rowAbs H j else columnAbs H j) ≤Q) →
        let θ := fun e=>effectiveCavityPhaseRatio C τ M h (degreeGateNormHorizon h) e
        let W := fun t=>effectiveWeightedLink (effectivePhysicalLink g u h)
          (effectivePhysicalArrivalRatio g u θ t) (effectivePhysicalRimRatio g u θ t)
        let F := fun t=>effectiveMatrixCLM (I:=effectivePhysicalSpoke g u) (W t)
        let E := effectiveOrderedEvolution right α F
        let R := effectiveOperatorMatrix (E β -
          ∑ l ∈ Finset.range (k+1), orderedLinkDyson right α F (fun _=>E α) l β)
        (∑ x,∑ y,(h*effectivePhysicalLink g u h x y)*|(if right then H*R else R*H) x y|) ≤
          (2*h)*(1+((k+1:ℕ):ℝ)*10^(k+1:ℕ))*((β-α)^(k+1)/((k+1).factorial:ℝ))*
            (2*(J:ℝ)*(1+20*Real.log N)^J+2)*Q := by
  obtain ⟨J,K,hMain⟩ := effective_native_anchor_operator_package ha haε hv hvε
  refine ⟨J,K-1,?_⟩
  filter_upwards [hMain,eventually_ge_atTop (12:ℕ)] with N hNmain hN
  intro r i g hg h T hw C
  obtain ⟨τ,M,hM,hU⟩ := hNmain r i g hg
  refine ⟨τ,M,hM,?_⟩
  intro u right α β hα hαβ hβ H Q hQ0 hQ θ W F E R
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hD1 : 1≤h := (native_moving_stripe_pointwise N hN i hg.1.1.1.1).1
  have hh : 0<h := zero_lt_one.trans_le hD1
  let c := 1+((K-1+1:ℕ):ℝ)*10^(K-1+1:ℕ)
  let P := 2*(J:ℝ)*(1+20*Real.log N)^J+2
  have hc : 0≤c := by unfold c; positivity
  have hP : 0≤P := by unfold P; positivity
  letI := effective_physical_spoke_nonempty g u
  have hEl := (hU u).2.2.1
  have hOne (t x y) : |W t x y|≤4 :=
    (hEl t x y).trans ((div_le_iff₀ hh).mpr (by linarith))
  have hProd := effective_native_fixed_word_make_positive W K hOne
    (fun ts ht x y=>(hU u).2.1 ts x y ht)
  cases right
  · exact effective_native_signed_left_closing hN ha g hg u (K-1) hα hαβ hc hP hQ0 H hQ τ M hβ hEl
      hProd (fun t ht=>(hU u).1 false α t hα ht.1 (ht.2.trans hβ))
  · exact effective_native_signed_right_closing hN ha g hg u (K-1) hα hαβ hc hP hQ0 H hQ τ M hβ hEl
      hProd (fun t ht=>(hU u).1 true α t hα ht.1 (ht.2.trans hβ))

#print axioms effective_native_both_closing_eventually
end
end JSP960.TrueFourCycle

