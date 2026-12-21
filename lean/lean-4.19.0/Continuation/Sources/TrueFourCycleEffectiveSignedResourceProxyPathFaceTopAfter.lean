module

public import TrueFourCycleEffectiveSignedResourceProxyPathCertificateAfter
public import TrueFourCycleEffectiveSignedPrefixSingleFaceBill
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset Filter
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Classical BigOperators Topology
noncomputable section

set_option maxHeartbeats 2000000 in
theorem effective_proxy_native_face_actual_occupied_long_after {a v : ℝ}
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
        let R := effectiveNativeRimMatrix g u h θ
        ∀ U V, 0≤U → 0≤V → U≤S → V≤S →
        let G := Icc 0 (min U V)
        let Mask := fun x y=>h*effectivePhysicalLink g u h x y
        let d := k+1
        let H := fun s=>Real.exp s • R s
        effectiveOccupiedAbs Mask (effectiveEntryIntegral (volume.restrict G) (fun s=>
          effectiveArmTotal F false s U*H s*(effectiveArmTotal F false s V)ᵀ -
            effectiveArmHead F false d s U*H s*(effectiveArmHead F false d s V)ᵀ)) ≤
          (4*B*(P*(U^d/(d.factorial:ℝ))+effectiveHeadBudget 2 0 U d*(V^d/(d.factorial:ℝ))))*
          (Real.exp (min U V)-1) := by
  obtain ⟨J,K,k,hkLower,hCert⟩ := effective_proxy_native_closing_certificate_after lower ha haε hv hvε
  have hField := effective_native_phase_family_of_strong_prefix ha haε hv hvε
  refine ⟨J,K,k,hkLower,?_⟩
  filter_upwards [hCert,hField,native_moving_stripe_jet_feasible v hv hvε,
    eventually_ge_atTop (12:ℕ)] with N hCertN hFieldN hFeasN hN
  intro r i g hg h T hw C
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hi : i≤lowerCommonSteps N := hg.1.1.1.1
  have hh : 0<h := zero_lt_one.trans_le (native_moving_stripe_pointwise N hN i hi).1
  obtain ⟨τ,M,hM,hCe⟩ := hCertN r i g hg
  obtain ⟨σ,L,hL,hLc,hClose⟩ := hFieldN r i g hg
  obtain ⟨_,_,_,_,_,_,hSmall,_,_⟩ := hFeasN i hi
  change 2200*((N:ℝ)^v)^3*nativeDegreeMovingStripe N i≤1 at hSmall
  refine ⟨τ,M,hM,?_⟩
  intro u S θ W F B P R U V hU hV hUS hVS G Mask d H
  have hθ (e t) : 1/2≤θ e t ∧ θ e t≤2 := by
    have hEq := effective_cavity_phase_profile_unique C τ σ M L hM hL hh e t
    unfold θ
    rw [hEq]
    have h := abs_le.mp (hClose e t)
    constructor <;> linarith only [h.1,h.2,hSmall]
  have hP : 0≤P := by unfold P; positivity
  have hB : 0≤B := by unfold B; positivity
  have hSym (x y) : Mask x y=Mask y x := by
    unfold Mask
    rw [effective_physical_link_symmetric g u h x y]
  have hθc (e) : Continuous (θ e) := effective_cavity_phase_ratio_continuous C τ M h S e
  have hRc : Continuous R := effective_native_rim_matrix_continuous g u h θ hθc
  have hR (s) (_hs : s ∈ Icc 0 S) :
      (∀ j,columnAbs (R s) j≤4) ∧ ∀ i,rowAbs (R s) i≤4 := by
    have h := effective_native_rim_matrix_cap g u h θ s (fun e=>(hθ e s).1) ((hCe u).rowcol_cap s)
    rw [show (2:ℝ)*2=4 by norm_num] at h
    exact ⟨h.2,h.1⟩
  exact (effective_native_certificate_integrates_single_face F Mask (hCe u) hSym hP
    (by norm_num : 0≤(4:ℝ)) hUS hVS R hRc hR).trans
    (effective_single_face_integrated_numerical_bill hU hV (by norm_num) hB hP d)

#print axioms effective_proxy_native_face_actual_occupied_long_after
end
end JSP960.TrueFourCycle

