module

public import TrueFourCycleEffectiveSignedResourceProxyPathSpokeDataAfter
public import TrueFourCycleEffectiveSignedPrefixSpokeBill
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset Filter
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Classical BigOperators Topology
noncomputable section

set_option maxHeartbeats 2000000 in
theorem effective_proxy_native_spoke_actual_occupied_long_after {a v : ℝ}
    (lower : ℕ) (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) :
    ∃ J K k : ℕ, lower≤k ∧ ∀ᶠ N : ℕ in atTop, ∀ r i : ℕ, ∀ g, degreeGateStrongPrefix N r a i g →
      let h := sharedBFLD N i
      let T := liveProposals (physicalCompleteOffers N) g
      let hw : ∀ p∈T,Eligible g p := fun _ hp=>(mem_filter.mp hp).2
      let C := physicalCatalog g T hw
      ∃ (τ : CutFace T) (M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T))),
        Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M) ∧
        ∀ (u : GraphVertex g),
        let S := degreeGateNormHorizon h
        let θ := fun e=>effectiveCavityPhaseRatio C τ M h S e
        let W := fun t=>effectiveWeightedLink (effectivePhysicalLink g u h)
          (effectivePhysicalArrivalRatio g u θ t) (effectivePhysicalRimRatio g u θ t)
        let F := fun t=>effectiveMatrixCLM (I:=effectivePhysicalSpoke g u) (W t)
        let B := ((2*h)*(1+((k+1:ℕ):ℝ)*10^(k+1:ℕ))*(2*(J:ℝ)*(1+20*Real.log N)^J+2))
        let P := 2*(K:ℝ)*(1+20*Real.log N)^K+2
        let H := effectiveNormalizedSpokeCentre (effectiveNativeRimMatrix g u h θ)
          (fun x : effectivePhysicalSpoke g u=>fun s=>Real.exp (-s)*θ x.1 s)
        ∀ U V, 0≤U → 0≤V → U≤S → V≤S →
        let G := Icc 0 U ×ˢ Icc 0 V
        let Mask := fun x y=>h*effectivePhysicalLink g u h x y
        let d := k+1
        effectiveOccupiedAbs Mask (effectiveEntryIntegral (volume.restrict G) (fun z=>
          effectiveArmTotal F false z.1 U*H z*(effectiveArmTotal F false z.2 V)ᵀ -
            effectiveArmHead F false d z.1 U*H z*(effectiveArmHead F false d z.2 V)ᵀ)) ≤
          (32*B*(P*(U^d/(d.factorial:ℝ))+effectiveHeadBudget 2 0 U d*(V^d/(d.factorial:ℝ))))*
          min (V*(Real.exp U-1)) (U*(Real.exp V-1)) := by
  obtain ⟨J,K,k,hkLower,hData⟩ := effective_proxy_native_spoke_closing_data_after lower ha haε hv hvε
  refine ⟨J,K,k,hkLower,?_⟩
  filter_upwards [hData,eventually_ge_atTop (12:ℕ)] with N hNdata hN
  intro r i g hg h T hw C
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hh : 0<h := zero_lt_one.trans_le (native_moving_stripe_pointwise N hN i hg.1.1.1.1).1
  obtain ⟨τ,M,hM,hData⟩ := hNdata r i g hg
  refine ⟨τ,M,hM,?_⟩
  intro u S θ W F B P H U V hU hV hUS hVS G Mask d
  have hB : 0≤B := by unfold B; positivity
  obtain ⟨hP,hCert,hH,hHC⟩ := hData u
  have hSym (x y) : Mask x y=Mask y x := by
    unfold Mask
    rw [effective_physical_link_symmetric g u h x y]
  exact (effective_native_certificate_integrates_spoke F Mask hCert hSym hP hUS hVS H hH hHC).trans
    (effective_spoke_integrated_numerical_bill hU hV hB hP d)

#print axioms effective_proxy_native_spoke_actual_occupied_long_after
end
end JSP960.TrueFourCycle

