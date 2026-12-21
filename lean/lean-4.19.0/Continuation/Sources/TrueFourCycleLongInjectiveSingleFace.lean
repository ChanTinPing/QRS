module

public import TrueFourCycleLongInjectiveSharpStripe
public import BookPrivateCavitySameMStaticTrueDegreeGateHostActualMovingData
public import BookPrivateCavitySameMStaticTrueDegreeGateHostMovingBaselineNumbers
public import BookPrivateCavitySameMStaticTrueDegreeGateMovingBudget
public import BookPrivateCavitySameMStaticTrueDegreeGateHostActualCal
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set NormedSpace JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 800000 in
theorem degree_gate_longInjective_moving_actual_baseline {a v : ℝ} (ha : 0<a) (hv : 0<v)
    (haε : a/4≤2*sharedCutEta) :
    ∀ᶠ N : ℕ in atTop,∀ i : ℕ,∀ G,
    t4ActualGood N a i G →
    sharedBFLBeforeStrips N canonicalBFLM longInjectiveGamma i G →
    let h := wheelCutDensity N (lowerCommonM₀ N) i
    let R := degreeGateNormHorizon h
    let δ := longInjectiveDelta N i
    let P := (N:ℝ)^v
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ q∈T,Eligible G q := fun _ hq=>(mem_filter.mp hq).2
    ∀ (X ζ : ℝ),1≤X→R≤X→P≤X→δ≤1→δ≤ζ→1/h≤ζ→3200*X^2*(1000*X^3*ζ)≤1→
    ∀ (τ : CutFace T),
    ∃ M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge G) (CutFace T)),
    Tendsto ((physicalCatalog G T hw).degreeGateParameterContinuousDepth τ) atTop (𝓝 M) ∧
    ∀ s₀ : ℝ,0≤s₀→s₀<R→∀ b ∈ Icc (0:ℝ) 1,
    let C := physicalCatalog G T hw
    let Z := C.degreeGateParameterClampedLog M h s₀
    let Y := degreeGateParameterClampedHit M h s₀
    (∀ s∈Icc 0 s₀,∀ e,|(Z s e).v b|≤500*X^3*ζ) ∧
    (∀ s∈Icc 0 s₀,∀ e q,q∈C.offers e→
      (0≤(Y s e q).v b ∧ |(Y s e q).v b|≤8*R/h ∧ (Y s e q).v b≤1/2) ∧
      |Real.exp ((C.degreeGateParameterFaceExponent (Z s) (Y s) e q).v b)|≤2 ∧
      |Real.exp ((C.degreeGateParameterFaceExponent (Z s) (Y s) e q).v b)-1|≤2200*X^3*ζ ∧
      |Real.exp ((C.degreeGateParameterBranchExponent (Z s) (Y s) e q).v b)|≤2 ∧
      |Real.exp ((C.degreeGateParameterBranchExponent (Z s) (Y s) e q).v b)-1|≤2200*X^3*ζ) := by
  filter_upwards [degree_gate_actual_prefix_semigroup ha hv haε,eventually_ge_atTop (12:ℕ)] with N hSem hN
  intro i G hg hSharp h R δ P T hw X ζ hX hRX hPX hδ1 hδζ hinv hsml τ
  obtain ⟨M,hM⟩ := degree_gate_parameter_vector_limit (physicalCatalog G T hw) τ
  refine ⟨M,hM,?_⟩
  intro s₀ hs₀ hs₀R b hb C Z Y
  have hi : i≤lowerCommonSteps N := hSharp.1
  have hDensity : sharedBFLD N i=h := by
    dsimp [h]
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  have hRowsLive := (sharedBFL_state_live hN (by norm_num [canonicalBFLM])
    (by norm_num [canonicalBFLM]) hSharp).2.2.2.2
  have hRow (e : CutEdge G) : |((edgeHitChoices T e.val).card:ℝ)-h|≤δ*h := by
    have H := hRowsLive e.val (List.mem_toFinset.mp e.2)
    rw [hDensity,←incidence_live_eq_tracking,incidence_eq_edgeHitChoices] at H
    exact H
  have hh : 0<h := by
    have H := wheel_integerCut_corridor hN (show 0≤sharedCutEta by norm_num [sharedCutEta])
      (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) i hi
    exact (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _).trans_le H.2.2.1
  have hP : 0≤P := by dsimp [P]; positivity
  have hδ : 0≤δ := mul_nonneg (by unfold bflSignedWeight; positivity)
    (sharedBFL_zeta_bound (γ:=longInjectiveGamma) hN hi (by norm_num [canonicalBFLM])).1.le
  have hRow' (e : CutEdge G) : |1-((edgeHitChoices T e.val).card:ℝ)/h|≤δ := by
    have h₁ := div_le_div_of_nonneg_right (hRow e) hh.le
    change |((edgeHitChoices T e.val).card:ℝ)-h|/h≤δ*h/h at h₁
    rw [mul_div_cancel_right₀ _ hh.ne'] at h₁
    have hAlg : 1-((edgeHitChoices T e.val).card:ℝ)/h =
      (h-((edgeHitChoices T e.val).card:ℝ))/h := by rw [sub_div,div_self hh.ne']
    rw [hAlg,abs_div,abs_of_pos hh,abs_sub_comm]
    exact h₁
  let R₀ := 1000*X^3*ζ
  obtain ⟨hlow,hhigh,hη,hηcap,hηr,hmarg⟩ := degree_gate_moving_baseline_numbers hh (hs₀.trans hs₀R.le)
    hP (show (0:ℝ)≤2 by norm_num) hδ hX hRX hPX le_rfl hδζ hinv hsml
  have hRows (e : CutEdge G) : |1-(((physicalCatalog G T hw).offers e).card:ℝ)/h|≤δ := by
    simpa only [degree_gate_physical_offers_card_exact] using hRow' e
  have hCard (e : CutEdge G) : (((physicalCatalog G T hw).offers e).card:ℝ)/h≤2 := by
    linarith only [(abs_le.mp (hRows e)).1,hδ1]
  obtain ⟨_,_,⟨e₀,he₀⟩,_⟩ := t4_actual_good_rows N hN a i G hg
  let e : CutEdge G := ⟨e₀,he₀⟩
  have hBase := degree_gate_signed_physical_baseline G T hw τ M hM b h s₀ R₀ δ 2 P hb hh hs₀ hs₀R
    hlow hhigh hδ (by norm_num) hP (by simpa only [degree_gate_physical_gate_transition] using hSem i hi G hg e) hCard hRows hηr hη hmarg
  have hEta : degreeGateCavityError h R R₀ δ 2 P≤500*X^3*ζ :=
    hηcap.trans_eq (by ring)
  have hRho : 8*R/h≤8*X*ζ := by
    rw [div_eq_mul_inv,←one_div]
    gcongr
  have hz : 0<ζ := (one_div_pos.mpr hh).trans_le hinv
  have hX0 : 0<X := zero_lt_one.trans_le hX
  have hX3 : X≤X^3 := by nlinarith [mul_nonneg hX0.le (sq_nonneg (X-1))]
  have hRho' := hRho.trans (show 8*X*ζ≤8*X^3*ζ by gcongr)
  refine ⟨fun s hs e'=>(hBase.1 s hs e').trans hEta,?_⟩
  intro s hs e' q hq
  obtain ⟨hY,hF,hFd,hB,hBd⟩ := hBase.2 s hs e' q hq
  have hS : 0≤X^3*ζ := by positivity
  refine ⟨hY,hF,hFd.trans ?_,hB,hBd.trans ?_⟩ <;> linarith only [hEta,hRho',hS]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
