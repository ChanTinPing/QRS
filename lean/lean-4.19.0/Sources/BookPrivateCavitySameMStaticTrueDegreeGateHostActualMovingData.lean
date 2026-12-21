module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostMovingBaselineActual
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalMatrix
public import TerminalDegreeNativeMovingStripeNoise
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Finset Set Filter NormedSpace JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators
noncomputable section

structure DegreeGateActualMovingData (g : Graph) (T : Finset Offer) (hw : ∀ q∈T,Eligible g q)
    (M : CutFace T→C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T)))
    (h X ζ : ℝ) where
  lim : ∀ τ,Tendsto ((physicalCatalog g T hw).degreeGateParameterContinuousDepth τ) atTop (𝓝 (M τ))
  semi : ∀ s∈Set.Icc 0 (degreeGateNormHorizon h),‖exp ℝ ((-s) • degreeGatePhysicalC g T hw h)‖≤X
  rows : ∀ i : CutEdge g, |(((physicalCatalog g T hw).offers i).card:ℝ)/h-1|≤ζ ∧ ((physicalCatalog g T hw).offers i).card≤(2*h:ℝ)
  base : ∀ S∈Set.Ico 0 (degreeGateNormHorizon h),∀ s∈Set.Icc 0 S,∀ b∈Set.Icc (0:ℝ) 1,∀ τ,
    let C := physicalCatalog g T hw
    let Z := C.degreeGateParameterClampedLog (M τ) h S s
    let Y := degreeGateParameterClampedHit (M τ) h S s
    (∀ e,Real.exp ((Z e).v b)≤Real.exp 1) ∧
    (∀ e q,q∈C.offers e→
      |(Y e q).v b|≤8*X/h ∧ (Y e q).v b≤1/2 ∧
      |Real.exp ((C.degreeGateParameterFaceExponent Z Y e q).v b)|≤2 ∧
      |Real.exp ((C.degreeGateParameterFaceExponent Z Y e q).v b)-1|≤2200*X^3*ζ ∧
      |Real.exp ((C.degreeGateParameterBranchExponent Z Y e q).v b)|≤2 ∧
      |Real.exp ((C.degreeGateParameterBranchExponent Z Y e q).v b)-1|≤2200*X^3*ζ)

set_option maxHeartbeats 1000000 in
theorem degree_gate_actual_moving_data {a v : ℝ} (ha : 0<a) (hv : 0<v)
    (haε : a/4≤2*sharedCutEta) (hvε : v≤canonicalBFLGamma/10000) :
    ∀ᶠ N : ℕ in atTop,∀ r i : ℕ,∀ g,degreeGateStrongPrefix N r a i g→
      let T := liveProposals (physicalCompleteOffers N) g
      let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
      ∃ M, DegreeGateActualMovingData g T hw M (sharedBFLD N i) ((N:ℝ)^v) (nativeDegreeMovingStripe N i) := by
  filter_upwards [degree_gate_actual_prefix_semigroup ha hv haε,degree_gate_moving_actual_baseline ha hv haε,
    native_moving_stripe_jet_feasible v hv hvε,eventually_ge_atTop (12:ℕ)] with N hSem hBase hFeas hN
  intro r i g hg T hw
  let X := (N:ℝ)^v
  let h := sharedBFLD N i
  let ζ := nativeDegreeMovingStripe N i
  let R := degreeGateNormHorizon h
  let C := physicalCatalog g T hw
  have hi : i≤lowerCommonSteps N := hg.1.1.1.1
  have hD : sharedBFLD N i=wheelCutDensity N (lowerCommonM₀ N) i := by
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]; rfl
  obtain ⟨_,_,⟨e₀,he₀⟩,_⟩ := t4_actual_good_rows N hN a i g hg.1
  let e : CutEdge g := ⟨e₀,he₀⟩
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hx : 1≤X := Real.one_le_rpow hn1 hv.le
  have hP := native_moving_stripe_pointwise N hN i hi
  obtain ⟨hh,_,hinv,hxinv,_⟩ := hP
  have hh0 : 0<h := zero_lt_one.trans_le hh
  -- Normalize the actual eligible-triangle counts before constructing the tape limit.
  obtain ⟨_,_,_,_,hζ1,hRX,hAbs,hBall,_⟩ := hFeas i hi
  have hζL : 1/h≤ζ := hinv.trans hxinv
  have hRows (j : CutEdge g) : |((C.offers j).card:ℝ)/h-1|≤ζ ∧ ((C.offers j).card:ℝ)≤2*h := by
    have H := degree_gate_true_moving_live_rows N r i a g hg j
    rw [←hD,←degree_gate_physical_offers_card_exact g T hw j] at H
    change |((C.offers j).card:ℝ)-h|≤ζ*h at H
    have H' := div_le_div_of_nonneg_right H hh0.le
    rw [mul_div_cancel_right₀ _ hh0.ne'] at H'
    refine ⟨?_,?_⟩
    · have hE : ((C.offers j).card:ℝ)/h-1=(((C.offers j).card:ℝ)-h)/h := by rw [sub_div,div_self hh0.ne']
      rwa [hE,abs_div,abs_of_pos hh0]
    · nlinarith only [(abs_le.mp H).2,mul_le_mul_of_nonneg_right hζ1 hh0.le]
  choose M hM using (fun τ : CutFace T=>degree_gate_parameter_vector_limit C τ)
  refine ⟨M,⟨hM,?_,hRows,?_⟩⟩
  · intro s hs
    unfold degreeGatePhysicalC
    rw [degree_gate_physical_gate_transition,hD]
    simpa only [←hD] using hSem i hi g hg.1 e s (by simpa only [←hD] using hs)
  · intro S hS s hs b hb τ
    have hE := hBase r i g hg X ζ hx (by simpa only [←hD] using hRX) le_rfl hζ1 le_rfl
      (by simpa only [←hD] using hζL) hBall τ (M τ) (hM τ) S hS.1
      (by simpa only [←hD] using hS.2) b hb
    rw [←hD] at hE
    refine ⟨fun e=>Real.exp_le_exp.mpr ((le_abs_self _).trans ((hE.1 s hs e).trans ?_)),?_⟩
    · nlinarith only [hAbs,show 0≤X^3*ζ by have := zero_le_one.trans hx; have := (one_div_pos.mpr hh0).le.trans hζL; positivity]
    · intro e q hq
      have H := hE.2 s hs e q hq
      exact ⟨H.1.2.1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRX (by norm_num)) hh0.le),
        H.1.2.2,H.2.1,H.2.2.1,H.2.2.2.1,H.2.2.2.2⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
