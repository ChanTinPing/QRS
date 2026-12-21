module

public import TrueFourCycleEffectiveSignedResourceProxyPathBoundaryCommonLong
public import TrueFourCycleEffectiveMixedNativeDuplicateChart
public import TrueFourCycleEffectiveSignedPrefixNativeRim
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset Filter
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped BigOperators Topology Classical
noncomputable section

set_option maxHeartbeats 7000000 in
/-- In a genuine accepted host the one-moving-arm boundary has the
same field and flattening as the interior. Its normalized absolute
long score costs only h times one exp(U), regardless of the empty
arm's physical deadline s. -/
theorem effective_native_boundary_actual_occupied_long {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) :
    ∃ K : ℕ, ∀ᶠ N : ℕ in atTop, ∀ r i : ℕ,∀ g,
      degreeGateStrongPrefix N r a i g →
      let h := sharedBFLD N i
      let T := liveProposals (physicalCompleteOffers N) g
      let hw : ∀ b∈T,Eligible g b := fun _ hb=>(mem_filter.mp hb).2
      let C := physicalCatalog g T hw
      ∃ (τ : CutFace T) (M : C(ClockWindow×ClockWindow,
          DegreeGateJetState (CutEdge g) (CutFace T))),
        Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M) ∧
        ∀ u : GraphVertex g,
        let S := degreeGateNormHorizon h
        let θ := fun e=>effectiveCavityPhaseRatio C τ M h S e
        let W := fun t=>effectiveWeightedLink (effectivePhysicalLink g u h)
          (effectivePhysicalArrivalRatio g u θ t) (effectivePhysicalRimRatio g u θ t)
        let F := fun t=> -(effectiveMatrixCLM (I:=effectivePhysicalSpoke g u) (W t))
        let MM := fun x y=>h*effectivePhysicalLink g u h x y
        let R := effectiveNativeRimMatrix g u h θ
        ∀ U, 0≤U → U≤S → ∀ len : Finset ℕ,(∀ p∈len,K+1≤p) →
        ∀ (m : effectivePhysicalSpoke g u→Measure ℝ) [∀ j,IsProbabilityMeasure (m j)],
          (∀ j,Continuous (offLifetimeTail (m j))) → ∀ s,
          (∀ j,0<offLifetimeTail (m j) s) →
        let φ := effectiveLinkPhysicalTime h
        effectiveOccupiedAbs MM (∑ p∈len,effectiveEntryIntegral (volume.restrict (Icc (0:ℝ) U))
          (fun z=>effectiveOperatorMatrix (orderedLinkDyson false z F (fun _=>1) p U)*
            effectiveProxyBoundaryNormalizedCentre R m φ s z))≤
          16*h*(1+((K+1:ℕ):ℝ)*10^(K+1:ℕ))*
            (U^(K+1)/((K+1).factorial:ℝ))*U*Real.exp U := by
  obtain ⟨K,η,hη,hChart⟩:=effective_native_mixed_duplicate_chart ha haε hv hvε
  refine ⟨K,?_⟩
  filter_upwards [hChart,effective_native_phase_family_of_strong_prefix ha haε hv hvε,
    native_moving_stripe_jet_feasible v hv hvε,eventually_ge_atTop (12:ℕ)]
    with N hChart hField hFeas hN
  intro r i g hg h T hw C
  obtain ⟨τ,M,hM,hUse⟩:=hChart r i g hg
  obtain ⟨σ,T₀,hT₀,_,hClose⟩:=hField r i g hg
  obtain ⟨_,_,_,_,_,_,hSmall,_,_⟩:=hFeas i hg.1.1.1.1
  change 2200*((N:ℝ)^v)^3*nativeDegreeMovingStripe N i≤1 at hSmall
  refine ⟨τ,M,hM,?_⟩
  intro u S θ W F MM R U hU hUS len hLen m hMP hMC s hMS φ
  letI := effective_physical_spoke_nonempty g u
  obtain ⟨hW,_,hEnt,hFrow,hWrow,hFlat,hMask,hMass,hNum⟩:=hUse u
  have hh : 0<h := zero_lt_one.trans_le (native_moving_stripe_pointwise N hN i hg.1.1.1.1).1
  have hθ (e : CutEdge g) (z : ℝ) : 1/2≤θ e z := by
    change 1/2≤effectiveCavityPhaseRatio C τ M h S e z
    rw [effective_cavity_phase_profile_unique C τ σ M T₀ hM hT₀ hh e z]
    have he := (abs_le.mp (hClose e z)).1
    linarith only [he,hSmall]
  let p := 1+(N:ℝ)^(-η)
  let k := 1+((K+1:ℕ):ℝ)*10^(K+1:ℕ)
  let cardR := (Fintype.card (effectivePhysicalSpoke g u):ℝ)
  let d := k*cardR⁻¹
  have hCard : 0<cardR := by unfold cardR;exact_mod_cast Fintype.card_pos
  have hp : 1≤p := le_add_of_nonneg_right (by positivity)
  have hp₂ : p≤2 := by
    have hN₁ : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
    have h := Real.rpow_le_rpow_of_exponent_le hN₁ (show -η≤0 by linarith)
    rw [Real.rpow_zero] at h
    unfold p
    linarith
  have hd : 0≤d := by unfold d k;positivity
  have hFlatF : ∀ ts : List ℝ,ts.length=K+1→∀ x y,
      |(ts.map (fun t=>effectiveOperatorMatrix (F t))).prod x y|≤d := by
    intro ts ht x y
    unfold F
    rw [effective_negated_word_abs]
    simpa only [effective_operator_matrix_clm] using hFlat ts ht x y
  have hRC (z : ℝ) (_ : z∈Icc (0:ℝ) U) :
      (∀ x y,0≤R z x y) ∧ ∀ y,columnAbs (R z) y≤4 := by
    have hMarg : effectiveTwoMarginals (effectiveMatrixCLM (W z)) p :=
      (effective_tm_neg _ _).1 (hFrow z)
    refine ⟨?_,fun y=>((effective_native_rim_matrix_cap g u h θ z
      (fun e=>hθ e z) hMarg).2 y).trans (by linarith)⟩
    intro x y
    have he := (effective_native_rim_matrix_as_weight g u h θ z x y)
    by_contra! hz
    have hneg := mul_neg_of_neg_of_pos hz (show 0<θ y.val z by linarith [hθ y.val z])
    exact (not_lt_of_ge (hEnt z x y).1) (he.symm.trans_lt hneg)
  have hRc : Continuous R := effective_native_rim_matrix_continuous _ _ _ _
    (fun e=>effective_cavity_phase_ratio_continuous C τ M h S e)
  have hφ : Continuous φ := by
    unfold φ effectiveLinkPhysicalTime
    fun_prop
  have hCorr : (p-1)*U≤Real.log 2 := by
    simpa only [add_zero] using (hNum U 0 hU le_rfl hUS (hU.trans hUS)).1
  have hBound := effective_proxy_boundary_common_long_cap W R hW hRc
    (fun z x y=>(hEnt z x y).1) m hMC φ hφ s hMS MM (fun x y=>(hMask x y).1)
    K len hLen hU hp hd (by norm_num : 0≤(4:ℝ)) hCorr hRC hFrow hFlatF
  have hMD : (∑ x,∑ y,MM x y)*d≤(2*h)*k := by
    refine (mul_le_mul_of_nonneg_right hMass hd).trans_eq ?_
    unfold d
    field_simp [hCard.ne']
    ring
  refine hBound.trans ?_
  calc
    _ ≤ 2*(((2*h)*k)*4)*(U^(K+1)/((K+1).factorial:ℝ))*U*Real.exp U := by gcongr
    _ = _ := by unfold k;ring

#print axioms effective_native_boundary_actual_occupied_long
end
end JSP960.TrueFourCycle
