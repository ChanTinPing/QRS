module

public import TrueFourCycleThinPositiveOldOwner
public import TrueFourCycleIndependentOffShortSoleAliasActualFreshCellAbsoluteTail
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut JSP960.TerminalDegreeAdaptive
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Interval Topology
noncomputable section

def offThinFreshArchiveCellScore (N d L a b : ℕ) (G : Graph)
    (base : Offer) (shared : Bool) : ℝ :=
  ∫ dial in (0:ℝ)..1,(1-dial)*offNativeRetainedDialScore N d G
    (offShortFreshActualRoster N d L 0 a b G base shared)
    (offShortReleaseActualGradient N base G) dial

def offThinFreshArchiveCellBill (L a b N i : ℕ) : ℝ :=
  (2*offShortReleaseGradientBound N i/offShortReleaseLiveFloor N i)*
    offShortFreshStoppedWidth L 0 a b N i

/-- Use the archived root signed stopped bound at every common depth,
before any temporal summation. The older aperture is explicit. -/
theorem off_thin_positive_fresh_archive_abs_annealed
    (r L a b : ℕ) (ha : a≤L) (hb : b≤L) (base : Offer) :
    ∀ᶠ N : ℕ in atTop,∀ i<lowerCommonSteps N,∃ D : ℕ,∀ d≥D,∀ shared : Bool,
      ordinaryJointThinChargeMean r N i (fun G=>|offThinFreshArchiveCellScore N d L a b G base shared|)≤
        offThinFreshArchiveCellBill L a b N i := by
  have hv := off_short_release_exponents.1
  have hv5 : 5*offShortReleaseV<offDeepGamma := by
    norm_num [offShortReleaseV,offDeepEta,offDeepGamma,offDeepM]
  have hA : 0<offDeepA := by norm_num [offDeepA]
  have hOld := ((tendsto_rpow_neg_atTop (show 0<offDeepA/2 by linarith)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ=>(N:ℝ)) atTop atTop)).const_mul 2
  rw [mul_zero] at hOld
  filter_upwards [off_short_fresh_actual_root_row_stopped L 0 a b ha hb,
      off_short_release_actual_gradient_bound,off_short_release_deep_guard_live_lower,
      off_short_release_actual_harmonic_grid,off_fresh_short_deep_gradient_parameters hv hv5,
      hOld.eventually_le_const (show (0:ℝ)<1 by norm_num),eventually_ge_atTop (12:ℕ)]
      with N hMom hGrad hLive hGrid hNum hOldN hN
  intro i hi
  let h := wheelCutDensity N (lowerCommonM₀ N) i
  let S := degreeGateNormHorizon h
  let ζ := offShortReleaseStripe N i
  let X := (N:ℝ)^offShortReleaseV
  let C := offShortReleaseGradientBound N i
  let M := offShortReleaseLiveFloor N i
  let T := physicalCompleteOffers N
  let H := offLongRootJointGuard r N
  have hi' : i≤actualCut offDeepEta N := by
    have hEta : sharedCutEta=offDeepEta := by norm_num [sharedCutEta,offDeepEta]
    rw [←hEta]
    exact hi.le
  have hEq : sharedBFLD N i=h := by
    change sharedBFLD N i=wheelCutDensity N (lowerCommonM₀ N) i
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  obtain ⟨hX,hSX,hh,hInv,_,_,hNum'⟩ := hNum i hi'
  rw [hEq] at hSX hh hInv
  change 1≤X at hX
  change S≤X at hSX
  change 1/h≤ζ at hInv
  change 3200*X^2*(1000*X^3*ζ)≤1 at hNum'
  have hp : 0<h := by linarith
  have hζ : 0≤ζ := (div_nonneg (by norm_num) hp.le).trans hInv
  have hSmall : ζ*S≤1 := by
    have hX4 : X≤X^5 := by
      simpa only [pow_one] using pow_le_pow_right₀ hX (show 1≤5 by decide)
    nlinarith only [hNum',mul_le_mul_of_nonneg_right hX4 hζ,mul_le_mul_of_nonneg_left hSX hζ]
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hn0 : 0<(N:ℝ) := by linarith
  have hδ : (N:ℝ)^(-offDeepA)≤1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : -offDeepA≤0)
  have hδS : 2*(N:ℝ)^(-offDeepA)*S≤1 := by
    have hvA : offShortReleaseV≤offDeepA/2 := by norm_num [offShortReleaseV,offDeepEta,offDeepA]
    calc
      _ ≤ 2*(N:ℝ)^(-offDeepA)*X := mul_le_mul_of_nonneg_left hSX (by positivity)
      _ ≤ 2*(N:ℝ)^(-(offDeepA/2)) := by
        unfold X
        rw [mul_assoc,←Real.rpow_add hn0]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) (by norm_num)
      _ ≤ _ := hOldN
  have hc : 0≤C := by unfold C offShortReleaseGradientBound bflSignedWeight; positivity
  have hm : 0<M := by
    have hiR : (i:ℝ)≤(lowerCommonSteps N:ℝ) := by exact_mod_cast hi.le
    have hm' : 0<lowerCommonM₀ N-3*(i:ℝ) := by linarith only [hiR,hGrid.1]
    change 0<(lowerCommonM₀ N-3*(i:ℝ))*h/6
    positivity
  obtain ⟨D,hD⟩ := hMom i hi.le
  refine ⟨D+offShortReleaseCutoff L N+1,?_⟩
  intro d hd shared
  let A (G : Graph) := offShortFreshActualRoster N d L 0 a b G base shared
  let F (G : Graph) (dial : ℝ) := offNativeRetainedDialScore N d G (A G)
    (offShortReleaseActualGradient N base G) dial
  let U (G : Graph) (dial : ℝ) := ∑ e : CutEdge G,
    |offShortFreshActualRootRow N d L 0 a b G base shared e dial|
  change guardedHostMean T H (fun G=>|∫ b in (0:ℝ)..1,(1-b)*F G b|)
    i 0 (physicalCompleteGraph N)≤_
  apply off_native_guarded_integrated_cost_bound T H F
    (fun G=>by
      unfold F offNativeRetainedDialScore
      simp only [mul_div_assoc]
      exact continuous_const.mul (off_native_retained_signed_dial_continuous N d G (A G)
          (offShortReleaseActualGradient N base G) 1))
    i 0 (physicalCompleteGraph N)
  intro dial hb'
  have hWidth := hD d hd base shared dial hb' hh hζ hSmall hδ hδS
  have hWidth' := (off_thin_guard_restrict_nonnegative T H (offShortReleaseGood N)
    (fun G=>U G dial) (fun G=>by unfold U; positivity) (fun _ _ H=>H.1) i 0 _).trans hWidth
  refine (degree_gate_guarded_mean_mono_terminal T H (fun G=>|F G dial|)
    (fun G=>(2*C/M)*U G dial) i 0 (physicalCompleteGraph N) (fun G hg=>?_)).trans ?_
  · have hgAt : H i G := by simpa only [Nat.zero_add] using hg
    have hMem : ∀ z∈A G,z.1∈G.toFinset := by
      intro z hz
      obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp hz
      exact (off_short_fresh_actual_selected_keys N d k L 0 a b G base shared z hk).1
    have h := off_short_native_signed_row_gradient N d G (A G) G.toFinset
      (offShortReleaseActualGradient N base G) dial C M hc hm (hLive i G hgAt.1.1) hMem
      (fun e _=>hGrad i G hgAt.1.1 base e)
    refine h.trans_eq (show _=(2*C/M)*U G dial by
      unfold U
      congr 1
      rw [←Finset.sum_attach]
      exact Finset.sum_congr rfl (fun e _=>congrArg abs
        (off_short_fresh_actual_roster_root N d L 0 a b G base shared e dial)))
  · rw [guardedHostMean_mul]
    exact mul_le_mul_of_nonneg_left hWidth' (by positivity)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
