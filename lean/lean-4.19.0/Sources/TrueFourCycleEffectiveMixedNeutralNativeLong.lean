module

public import TrueFourCycleEffectiveMixedNativeSpokeFaceJoint
public import TrueFourCycleEffectiveSignedPrefixSingleFaceTop
public import TrueFourCycleEffectiveMixedNeutralUnitBudget
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set Filter MeasureTheory Matrix
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 3400000 in
theorem effective_native_neutral_signed_spoke_face {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) :
    ∃ J K k : ℕ, ∀ᶠ N : ℕ in atTop, ∀ r i : ℕ, ∀ g, degreeGateStrongPrefix N r a i g →
      let h := sharedBFLD N i
      let T := liveProposals (physicalCompleteOffers N) g
      let hw : ∀ b∈T,Eligible g b := fun _ hb=>(mem_filter.mp hb).2
      let C := physicalCatalog g T hw
      ∃ (τ : CutFace T) (M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T))),
        Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M) ∧
        ∀ U, 0≤U → U≤degreeGateNormHorizon h →
        let θ := fun e=>effectiveCavityPhaseRatio C τ M h (degreeGateNormHorizon h) e
        let d := k+1
        let B := ((2*h)*(1+(d:ℝ)*10^d)*(2*(J:ℝ)*(1+20*Real.log N)^J+2))
        let P := 2*(K:ℝ)*(1+20*Real.log N)^K+2
        let A := B*((P+effectiveHeadBudget 2 0 U d)*(U^d/(d.factorial:ℝ)))
        (∑ u : GraphVertex g,
          let W := fun t=>effectiveWeightedLink (effectivePhysicalLink g u h)
            (effectivePhysicalArrivalRatio g u θ t) (effectivePhysicalRimRatio g u θ t)
          let F := fun t=>effectiveMatrixCLM (I:=effectivePhysicalSpoke g u) (W t)
          let Mask := fun x y=>h*effectivePhysicalLink g u h x y
          let R := effectiveNativeRimMatrix g u h θ
          let H₀ := effectiveNormalizedSpokeCentre R
            (fun x : effectivePhysicalSpoke g u=>fun s=>Real.exp (-s)*θ x.1 s)
          let H₁ := fun s=>Real.exp s • R s
          effectiveNativeMixedSpokeScore F Mask H₀ k U U + effectiveNativeMixedFaceScore F Mask H₁ k U U)≤
          (N:ℝ)*(32*U+4)*A*Real.exp U := by
  obtain ⟨J,K,k,hD⟩ := effective_native_spoke_closing_data ha haε hv hvε
  have hField := effective_native_phase_family_of_strong_prefix ha haε hv hvε
  refine ⟨J,K,k,?_⟩
  filter_upwards [hD,hField,native_moving_stripe_jet_feasible v hv hvε,eventually_ge_atTop (12:ℕ)]
    with N hDN hFieldN hFeasN hN
  intro r i g hg h T hw C
  have hi : i≤lowerCommonSteps N := hg.1.1.1.1
  have hh : 0<h := zero_lt_one.trans_le (native_moving_stripe_pointwise N hN i hi).1
  obtain ⟨τ,M,hM,hData⟩ := hDN r i g hg
  obtain ⟨σ,L,hL,_,hClose⟩ := hFieldN r i g hg
  obtain ⟨_,_,_,_,_,_,hSmall,_,_⟩ := hFeasN i hi
  change 2200*((N:ℝ)^v)^3*nativeDegreeMovingStripe N i≤1 at hSmall
  refine ⟨τ,M,hM,?_⟩
  intro U hU hUS θ d B P A
  have hθ (e t) : 1/2≤θ e t ∧ θ e t≤2 := by
    have hEq := effective_cavity_phase_profile_unique C τ σ M L hM hL hh e t
    unfold θ
    rw [hEq]
    have h := abs_le.mp (hClose e t)
    constructor <;> linarith only [h.1,h.2,hSmall]
  have hB : 0≤B := by unfold B; positivity
  have hP : 0≤P := by unfold P; positivity
  have hHead : 0≤effectiveHeadBudget 2 0 U d := effective_head_budget_nonneg (by norm_num) hU d
  have hA : 0≤A := by unfold A; positivity
  let b := (32*U+4)*A*Real.exp U
  have hb : 0≤b := by unfold b; positivity
  refine (effective_actual_prefix_sum_anchors hg _ hb ?_).trans_eq (by unfold b; ring)
  intro u
  let F := fun t=>effectiveMatrixCLM (I:=effectivePhysicalSpoke g u) (effectiveWeightedLink
      (effectivePhysicalLink g u h) (effectivePhysicalArrivalRatio g u θ t) (effectivePhysicalRimRatio g u θ t))
  let Mask := fun x y=>h*effectivePhysicalLink g u h x y
  let R := effectiveNativeRimMatrix g u h θ
  let H₀ := effectiveNormalizedSpokeCentre R (fun x : effectivePhysicalSpoke g u=>fun s=>Real.exp (-s)*θ x.1 s)
  let H₁ := fun s=>Real.exp s • R s
  change effectiveNativeMixedSpokeScore F Mask H₀ k U U+effectiveNativeMixedFaceScore F Mask H₁ k U U≤b
  obtain ⟨_,hCert,hH,hHC⟩ := hData u
  have hSym (x y) : Mask x y=Mask y x := by
    unfold Mask
    rw [effective_physical_link_symmetric g u h x y]
  have hS := (effective_native_certificate_integrates_spoke F Mask hCert hSym hP hUS hUS H₀ hH hHC).trans
    (effective_spoke_integrated_numerical_bill hU hU hB hP d)
  have hθc (e) : Continuous (θ e) := effective_cavity_phase_ratio_continuous C τ M h _ e
  have hRc : Continuous R := effective_native_rim_matrix_continuous g u h θ hθc
  have hR (s) (_hs : s ∈ Icc 0 (degreeGateNormHorizon h)) :
      (∀ j,columnAbs (R s) j≤4) ∧ ∀ i,rowAbs (R s) i≤4 := by
    have h := effective_native_rim_matrix_cap g u h θ s (fun e=>(hθ e s).1) (hCert.rowcol_cap s)
    rw [show (2:ℝ)*2=4 by norm_num] at h
    exact ⟨h.2,h.1⟩
  have hF := (effective_native_certificate_integrates_single_face F Mask hCert hSym hP
    (by norm_num : 0≤(4:ℝ)) hUS hUS R hRc hR).trans
    (effective_single_face_integrated_numerical_bill hU hU (by norm_num) hB hP d)
  have hS' : effectiveNativeMixedSpokeScore F Mask H₀ k U U ≤ 32*A*(U*(Real.exp U-1)) := by
    have h' := hS.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
    refine h'.trans_eq ?_
    unfold A
    ring
  have hF' : effectiveNativeMixedFaceScore F Mask H₁ k U U ≤ 4*A*(Real.exp U-1) := by
    unfold effectiveNativeMixedFaceScore H₁
    rw [min_self]
    rw [min_self] at hF
    refine hF.trans_eq ?_
    unfold A
    ring
  refine (add_le_add hS' hF').trans ?_
  calc
    _ = (32*U+4)*A*(Real.exp U-1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self _ (by norm_num)) (by positivity)

#print axioms effective_native_neutral_signed_spoke_face
end
end JSP960.TrueFourCycle

