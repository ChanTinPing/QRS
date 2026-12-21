module

public import TrueFourCycleEffectiveSignedPrefixCompact
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset Filter
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Classical BigOperators Topology
noncomputable section

structure EffectiveNativeClosingCertificate {I : Type*} [Fintype I] [DecidableEq I]
    (F : ℝ→EffectiveEucEnd I) (Mask : Matrix I I ℝ) (k : ℕ) (S B P : ℝ) : Prop where
  mask_nonnegative : ∀ i j,0≤Mask i j
  continuous_field : Continuous F
  rowcol_cap : ∀ t,effectiveTwoMarginals (F t) 2
  norm_cap : ∀ t,‖F t‖≤2
  signed_flow : ∀ (right : Bool) (a b : ℝ),0≤a → a≤b → b≤S →
    effectiveTwoMarginals (effectiveOrderedEvolution right a F b) P
  closing : ∀ (right : Bool) (a b : ℝ),0≤a → a≤b → b≤S →
    ∀ (H : Matrix I I ℝ) (Q : ℝ),0≤Q →
    (∀ j,(if right then rowAbs H j else columnAbs H j)≤Q) →
    let U := effectiveArmTotal F right a b-effectiveArmHead F right k a b
    effectiveOccupiedAbs Mask (if right then H*U else U*H) ≤
      B*((b-a)^k/(k.factorial:ℝ))*Q

set_option maxHeartbeats 1800000 in
theorem effective_native_closing_certificate {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) :
    ∃ J K k : ℕ, ∀ᶠ N : ℕ in atTop, ∀ r i : ℕ, ∀ g, degreeGateStrongPrefix N r a i g →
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
        EffectiveNativeClosingCertificate F (fun x y=>h*effectivePhysicalLink g u h x y) (k+1) S
          ((2*h)*(1+((k+1:ℕ):ℝ)*10^(k+1:ℕ))*(2*(J:ℝ)*(1+20*Real.log N)^J+2))
          (2*(K:ℝ)*(1+20*Real.log N)^K+2) := by
  obtain ⟨J,k,hCl⟩ := effective_native_both_closing_eventually ha haε hv hvε
  obtain ⟨K,ℓ,hFl⟩ := effective_native_anchor_operator_package ha haε hv hvε
  obtain ⟨η,hη,hCa⟩ := effective_native_anchor_positive_caps ha haε hv hvε
  refine ⟨J,K,k,?_⟩
  filter_upwards [hCl,hFl,hCa,eventually_ge_atTop (12:ℕ)] with N hClN hFlN hCaN hN
  intro r i g hg h T hw C
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hh : 0<h := zero_lt_one.trans_le (native_moving_stripe_pointwise N hN i hg.1.1.1.1).1
  obtain ⟨τ,M,hM,hClo⟩ := hClN r i g hg
  obtain ⟨σ,L,hL,hFlow⟩ := hFlN r i g hg
  obtain ⟨κ,V,hV,hCap⟩ := hCaN r i g hg
  refine ⟨τ,M,hM,?_⟩
  intro u S θ W F
  have hθ (e) : Continuous (θ e) := effective_cavity_phase_ratio_continuous C τ M h S e
  have hW : Continuous W := by
    apply continuous_pi
    intro x
    apply continuous_pi
    intro y
    exact (continuous_const.mul (hθ y.1)).mul (effective_physical_rim_ratio_continuous g u θ hθ x y)
  have hF : Continuous F := effective_matrix_clm_continuous.comp hW
  have hEq (σ' : CutFace T) (L' : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T)))
      (hL' : Tendsto (C.degreeGateParameterContinuousDepth σ') atTop (𝓝 L')) :
      θ = fun e=>effectiveCavityPhaseRatio C σ' L' h S e := by
    funext e t
    exact effective_cavity_phase_profile_unique C τ σ' M L' hM hL' hh e t
  have hCap2 : 1+(N:ℝ)^(-η) ≤ 2 := by
    have h : (N:ℝ)^(-η)≤(N:ℝ)^(0:ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    rw [Real.rpow_zero] at h
    linarith
  have hFM (t) : effectiveTwoMarginals (F t) 2 := by
    unfold effectiveTwoMarginals
    change (∀ x,rowAbs (effectiveOperatorMatrix (effectiveMatrixCLM (I:=effectivePhysicalSpoke g u) (W t))) x≤2) ∧ _
    rw [effective_operator_matrix_clm]
    constructor
    · intro x
      unfold W
      rw [hEq κ V hV]
      exact ((hCap u).1 t x).trans hCap2
    · intro y
      unfold W
      rw [hEq κ V hV]
      exact ((hCap u).2.1 t y).trans hCap2
  refine ⟨fun x y=>mul_nonneg hh.le (effective_physical_link_nonneg g u hh.le x y),
    hF,hFM,fun t=>signed_operator_absolute_row_column (F t) (by norm_num) (hFM t).1 (hFM t).2,?_,?_⟩
  · intro right α β hα hαβ hβ
    unfold F W
    rw [hEq σ L hL]
    exact (hFlow u).1 right α β hα hαβ hβ
  · intro right α β hα hαβ hβ H Q hQ hM' U
    unfold effectiveOccupiedAbs U
    rw [effective_arm_total_sub_head]
    have h := hClo u right α β hα hαβ hβ H Q hQ hM'
    convert h using 1; ring

#print axioms effective_native_closing_certificate
end
end JSP960.TrueFourCycle

