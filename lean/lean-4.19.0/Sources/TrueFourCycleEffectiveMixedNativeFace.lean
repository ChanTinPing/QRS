module

public import TrueFourCycleEffectiveMixedNativeMaskMass
public import TrueFourCycleEffectiveMixedNativeScalars
public import TrueFourCycleEffectiveMixedPositiveOccupiedFace
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset Filter
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Classical BigOperators Topology
noncomputable section

set_option maxHeartbeats 3000000 in
theorem effective_native_mixed_positive_face_long {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) :
    ∃ k : ℕ, ∀ᶠ N : ℕ in atTop, ∀ r i : ℕ, ∀ g, degreeGateStrongPrefix N r a i g →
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
        let F := fun t=> -(effectiveMatrixCLM (I:=effectivePhysicalSpoke g u) (W t))
        let H := fun s=>Real.exp s • effectiveNativeRimMatrix g u h θ s
        ∀ U V, 0≤U → 0≤V → U≤S → V≤S →
        let G := Icc 0 (min U V)
        let Mask := fun x y=>h*effectivePhysicalLink g u h x y
        let d := k+1
        effectiveOccupiedAbs Mask (effectiveEntryIntegral (volume.restrict G) (fun z=>
          effectiveArmTotal F false z U*H z*(effectiveArmTotal F false z V)ᵀ -
            effectiveArmHead F false d z U*H z*(effectiveArmHead F false d z V)ᵀ)) ≤
          2*((2*h)*(1+(d:ℝ)*10^d)*4)*
            (U^d/(d.factorial:ℝ)+V^d/(d.factorial:ℝ))*Real.exp (U+V) := by
  obtain ⟨J,K,k,hData⟩ := effective_native_spoke_closing_data ha haε hv hvε
  obtain ⟨J',L,hWord⟩ := effective_native_anchor_operator_package ha haε hv hvε
  obtain ⟨η,hη,hCaps⟩ := effective_native_anchor_positive_caps ha haε hv hvε
  have hField := effective_native_phase_family_of_strong_prefix ha haε hv hvε
  refine ⟨L-1,?_⟩
  filter_upwards [hData,hWord,hCaps,effective_mixed_log_span_correction hη,hField,
    native_moving_stripe_jet_feasible v hv hvε,eventually_ge_atTop (12:ℕ)] with N hDataN hWordN hCapsN hLog hFieldN hFeasN hN
  intro r i g hg h T hw C
  obtain ⟨τ,M,hM,hData⟩ := hDataN r i g hg
  obtain ⟨σ,L',hL',hWord⟩ := hWordN r i g hg
  obtain ⟨κ,V',hV',hCap⟩ := hCapsN r i g hg
  obtain ⟨σ₀,L₀,hL₀,_,hClose⟩ := hFieldN r i g hg
  obtain ⟨_,_,_,_,_,_,hSmall,_,_⟩ := hFeasN i hg.1.1.1.1
  change 2200*((N:ℝ)^v)^3*nativeDegreeMovingStripe N i≤1 at hSmall
  refine ⟨τ,M,hM,?_⟩
  intro u S θ W F H U V hU hV hUS hVS G Mask d
  obtain ⟨_,hCert,_,_⟩ := hData u
  letI := effective_physical_spoke_nonempty g u
  have hN3 : (3:ℝ)≤N := by exact_mod_cast (show 3≤N by omega)
  obtain ⟨hD1,hD2,_,_,_⟩ := native_moving_stripe_pointwise N hN i hg.1.1.1.1
  have hh : 0<h := zero_lt_one.trans_le hD1
  have hSlog : S≤Real.log N := effective_anchor_horizon_log hN3 hh hD2
  have hEq (σ' : CutFace T) (L'' : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T)))
      (hL'' : Tendsto (C.degreeGateParameterContinuousDepth σ') atTop (𝓝 L'')) :
      θ = fun e=>effectiveCavityPhaseRatio C σ' L'' h S e := by
    funext e t
    exact effective_cavity_phase_profile_unique C τ σ' M L'' hM hL'' hh e t
  let p := 1+(N:ℝ)^(-η)
  let c := 1+(d:ℝ)*10^d
  let cardR := (Fintype.card (effectivePhysicalSpoke g u):ℝ)
  have hm : 0 < cardR := by unfold cardR; exact_mod_cast Fintype.card_pos
  have hp : 1≤p := by unfold p; exact le_add_of_nonneg_right (by positivity)
  have hc : 0≤c := by unfold c; positivity
  have hRows (t) : effectiveTwoMarginals (F t) p := by
    apply (effective_tm_neg _ _).2
    unfold effectiveTwoMarginals
    rw [effective_operator_matrix_clm]
    unfold W
    rw [hEq κ V' hV']
    exact ⟨(hCap u).1 t,(hCap u).2.1 t⟩
  have hFlat : ∀ ts : List ℝ,ts.length=L-1+1 → ∀ x y,
      |(ts.map (fun t=>effectiveOperatorMatrix (F t))).prod x y|≤c*cardR⁻¹ := by
    intro ts ht x y
    unfold F
    rw [effective_negated_word_abs]
    simp only [effective_operator_matrix_clm]
    have hW0 : ∀ t x y,|W t x y|≤4 := by
      intro t x y
      unfold W
      rw [hEq σ L' hL']
      exact ((hWord u).2.2.1 t x y).trans (by rw [div_le_iff₀ hh]; linarith)
    apply effective_native_fixed_word_make_positive W L hW0 _ ts ht x y
    unfold W
    rw [hEq σ L' hL']
    exact fun ts ht x y => (hWord u).2.1 ts x y ht
  have hSym (x y) : Mask x y=Mask y x := by
    unfold Mask
    rw [effective_physical_link_symmetric g u h x y]
  have hθ (e t) : 1/2≤θ e t ∧ θ e t≤2 := by
    rw [hEq σ₀ L₀ hL₀]
    have he := abs_le.mp (hClose e t)
    constructor <;> linarith only [he.1,he.2,hSmall]
  have hθc (e) : Continuous (θ e) := effective_cavity_phase_ratio_continuous C τ M h S e
  have hH : Continuous H := Real.continuous_exp.smul (effective_native_rim_matrix_continuous g u h θ hθc)
  have hHC (s : ℝ) (_ : s∈Icc 0 (min U V)) :
      (∀ j,columnAbs (H s) j≤4*Real.exp s) ∧ ∀ i,rowAbs (H s) i≤4*Real.exp s := by
    have hR := effective_native_rim_matrix_cap g u h θ s (fun e=>(hθ e s).1) (hCert.rowcol_cap s)
    rw [show (2:ℝ)*2=4 by norm_num] at hR
    constructor
    · intro j
      unfold H columnAbs
      simp only [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (Real.exp_nonneg s),←Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (hR.2 j) (Real.exp_nonneg s)).trans_eq (mul_comm _ _)
    · intro i
      unfold H rowAbs
      simp only [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (Real.exp_nonneg s),←Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (hR.1 i) (Real.exp_nonneg s)).trans_eq (mul_comm _ _)
  have hMain := effective_mixed_occupied_positive_face_long F hCert.continuous_field.neg (L-1)
    hp (mul_nonneg hc (inv_nonneg.mpr hm.le)) (by norm_num : (0:ℝ)≤4) hU hV
    (hLog U V (hUS.trans hSlog) (hVS.trans hSlog))
    hRows hFlat Mask hCert.mask_nonnegative hSym H hH hHC
  refine hMain.trans ?_
  have hm' := effective_native_occupied_mask_mass hN ha g hg u
  change ∑ x,∑ y,Mask x y≤cardR*(2*h) at hm'
  have hh' := mul_le_mul_of_nonneg_right hm' (mul_nonneg hc (inv_nonneg.mpr hm.le))
  have hR : (∑ x,∑ y,Mask x y)*(c*cardR⁻¹)≤(2*h)*c := by
    refine hh'.trans_eq ?_
    field_simp [hm.ne']; ring
  gcongr

#print axioms effective_native_mixed_positive_face_long
end
end JSP960.TrueFourCycle


