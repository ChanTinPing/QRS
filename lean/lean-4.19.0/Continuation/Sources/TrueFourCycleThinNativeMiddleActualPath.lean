module

public import TrueFourCycleThinNativeMiddleResidue
public import TrueFourCycleIndependentOffShortTrueRootForkActualCal
public import TrueFourCycleIndependentOffNativeTrueLongRootForkJointAcceptedGuard
public import TrueFourCycleIndependentOffNativeTrueLongRootForkSharpGradient
public import TrueFourCycleIndependentOffShortActualReleaseHarmonic
public import TrueFourCycleIndependentOffShortGuardedDialFubini
public import TrueFourCycleLongInjectiveAcceptedMiddleTail
public import TrueFourCycleLongInjectiveActualMiddleContinuous
public import TerminalDegreeNativeMovingStripeFeasible
public import BookPrivateCavitySameMStaticTrueDegreeGateHostGoodMean
public import BookPrivateCavitySameMStaticTrueDegreeGateHostPhysicalDriftBudget
@[expose] public section

/-! Source only. The unrestricted native middle atlas has one
pre-rank residual-depth schedule and a summable deterministic price. -/
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set Real MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.IntegerCut JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators Topology ENNReal Interval
noncomputable section

theorem off_thin_actual_middle_uniform_selection (r L : ℕ) (base : Offer) :
    ∀ᶠ N : ℕ in atTop,∃ Q : ℕ→ℕ,∀ i≤lowerCommonSteps N,∀ q≥Q i,
      ∀ d G,offLongRootJointGuard r N i G → ∀ b∈Icc (0:ℝ) 1,
      ∀ Select : DegreeGateHostMarkedObject→Prop,
        |offThinPhysicalMiddleDial N d q (longInjectiveMiddleLogCut N 10) G
          Select (offShortReleaseActualGradient N base G) b|≤96*(N:ℝ)^(-6:ℝ) := by
  obtain ⟨C,hC,hGrad⟩ := off_long_root_sharp_actual_gradient
  let β := longInjectiveGradGain
  have hβ : 0<β := by
    unfold β longInjectiveGradGain
    exact div_pos terminalUniformDegreeExponent_pos (by norm_num)
  have hGap : 1/2-β<(1:ℝ) := by linarith only [hβ]
  have ha : 0<offShortReleaseCutA := by
    norm_num [offShortReleaseCutA,canonicalBFLGamma,canonicalBFLM]
  filter_upwards [off_short_true_root_fork_actual_uniform_cal L,hGrad,
    eventual_const_rpow_absorption (c:=C) hGap,eventually_ge_atTop (12:ℕ)]
    with N hCal hGrad hPower hN
  let Q (i : ℕ) := if hi : i≤lowerCommonSteps N then Classical.choose (hCal i hi) else 0
  refine ⟨Q,?_⟩
  intro i hi q hq d G hg b hb Select
  let h := sharedBFLD N i
  let A := offShortReleaseCutA
  let W : ℕ := ⌈2*h⌉₊
  let dial := ENNReal.ofReal b
  let : Fact (dial≤1) := ⟨by unfold dial; simpa using ENNReal.ofReal_le_ofReal hb.2⟩
  have hOne : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hN0 : 0<(N:ℝ) := zero_lt_one.trans_le hOne
  obtain ⟨hh,hhN,_,_,_⟩ := native_moving_stripe_pointwise N hN i hi
  have hEq : h=wheelCutDensity N (lowerCommonM₀ N) i := by
    change sharedBFLD N i=wheelCutDensity N (lowerCommonM₀ N) i
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  have hW : (W:ℝ)≤3*h := by
    have H := Nat.ceil_lt_add_one (show 0≤2*h from mul_nonneg (by norm_num) (zero_le_one.trans hh))
    unfold W
    linarith only [H,hh]
  have hχ : (N:ℝ)^(-A)≤1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hOne (show -A≤(0:ℝ) by unfold A; linarith only [ha])
  have hW' : (1+(N:ℝ)^(-A))*wheelCutDensity N (lowerCommonM₀ N) i≤W := by
    rw [←hEq]
    exact (mul_le_mul_of_nonneg_right (show 1+(N:ℝ)^(-A)≤2 by linarith only [hχ])
      (zero_le_one.trans hh)).trans (Nat.le_ceil _)
  have hRow := degree_gate_native_host_row_bound N A i W G hg.1.2.1 hW'
  have hqChoice : Classical.choose (hCal i hi)≤q := by
    simpa only [Q,dite_eq_left hi] using hq
  have hCal' : DegreeGatePhysicalRowCal N q G dial h 2 := by
    have H := (Classical.choose_spec (hCal i hi)) G hg.1 dial
    intro τ ht j hj e Z hZ s hs
    rw [hEq]
    exact H τ ht j (hqChoice.trans hj) e Z hZ s hs
  have hLive := degree_gate_t4_good_nonempty N hN A ha i G hg.1.2.1
  have hG (e : Edge) (_ : e∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G)) :
      |offShortReleaseActualGradient N base G e|≤(N:ℝ) := by
    have H := hGrad r i G hg.2.2 base e
    change |offShortReleaseActualGradient N base G e|≤C*Real.sqrt (N:ℝ)*(N:ℝ)^(-β) at H
    rw [Real.sqrt_eq_rpow,mul_assoc,←Real.rpow_add hN0,show (1/2:ℝ)+(-β)=1/2-β by ring] at H
    exact H.trans (hPower.trans_eq (Real.rpow_one _))
  have H := off_thin_physical_middle_any_selection_rate N d q W G h (by omega)
    hh hhN hW dial hCal' hRow (offShortReleaseActualGradient N base G) hG hLive Select
  simpa only [dial,ENNReal.toReal_ofReal hb.1] using H

def offThinNativeMiddlePath (N : ℕ) (q d : ℕ→ℕ) (base : Offer)
    (Select : ℕ→Graph→DegreeGateHostMarkedObject→Prop)
    (w : PrefixTrace (lowerCommonSteps N)) : ℝ :=
  ∑ i∈Finset.Ico (actualCut (3/20:ℝ) N) (lowerCommonSteps N),
    let G := offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) w
    ∫ b in (0:ℝ)..1,(1-b)*offThinPhysicalMiddleDial N (d i) (q i)
      (longInjectiveMiddleLogCut N 10) G (Select i G) (offShortReleaseActualGradient N base G) b

theorem off_thin_physical_middle_dial_continuous
    (N d q J : ℕ) (G : Graph) (Select : DegreeGateHostMarkedObject→Prop) (K : Edge→ℝ) :
    Continuous (offThinPhysicalMiddleDial N d q J G Select K) := by
  unfold offThinPhysicalMiddleDial
  refine (continuous_finsetSum _ (fun e _=>continuous_finsetSum _ (fun t _=>?_))).div_const _
  exact continuous_const.mul (continuous_const.mul (continuous_finsetSum _
    (fun z _=>longInjective_native_mark_dial_continuous N d G 1 z)))

def offThinArchivedCleanMiddlePath (N : ℕ) (q d : ℕ→ℕ) (base : Offer)
    (S : ℕ→Graph→DegreeGateHostMarkedObject→Prop)
    (w : PrefixTrace (lowerCommonSteps N)) : ℝ :=
  ∑ i∈Finset.Ico (actualCut (3/20:ℝ) N) (lowerCommonSteps N),
    let G := offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) w
    ∫ b in (0:ℝ)..1,(1-b)*longInjectiveActualMiddleScore N (d i) (q i)
      (longInjectiveMiddleLogCut N 10) G (S i G) (offShortReleaseActualGradient N base G) b

theorem off_thin_native_middle_path_split_archived_and_residue
    (N : ℕ) (q d : ℕ→ℕ) (base : Offer)
    (S : ℕ→Graph→DegreeGateHostMarkedObject→Prop)
    (w : PrefixTrace (lowerCommonSteps N)) :
    offThinNativeMiddlePath N q d base (fun _ _ _=>True) w =
      offThinArchivedCleanMiddlePath N q d base S w+
        offThinNativeMiddlePath N q d base
          (fun i G z=>¬offThinAlreadyPaidMiddle N (d i) G (S i G) z) w := by
  unfold offThinNativeMiddlePath offThinArchivedCleanMiddlePath
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let G := offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) w
  let J := longInjectiveMiddleLogCut N 10
  let K := offShortReleaseActualGradient N base G
  let A := longInjectiveActualMiddleScore N (d i) (q i) J G (S i G) K
  let R := offThinPhysicalMiddleDial N (d i) (q i) J G
    (fun z=>¬offThinAlreadyPaidMiddle N (d i) G (S i G) z) K
  have hA : IntervalIntegrable (fun b : ℝ=>(1-b)*A b) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul
      (longInjective_actual_middle_score_continuous N (d i) (q i) J G (S i G) K)).intervalIntegrable _ _
  have hR : IntervalIntegrable (fun b : ℝ=>(1-b)*R b) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul
      (off_thin_physical_middle_dial_continuous N (d i) (q i) J G _ K)).intervalIntegrable _ _
  change (∫ b in (0:ℝ)..1,(1-b)*offThinPhysicalMiddleDial N (d i) (q i) J G
    (fun _=>True) K b)=(∫ b in (0:ℝ)..1,(1-b)*A b)+(∫ b in (0:ℝ)..1,(1-b)*R b)
  rw [←intervalIntegral.integral_add hA hR]
  apply intervalIntegral.integral_congr
  intro b _
  change (1-b)*offThinPhysicalMiddleDial N (d i) (q i) J G (fun _=>True) K b =
    (1-b)*A b+(1-b)*R b
  rw [off_thin_middle_dial_split_archived_and_residue N (d i) (q i) J G (S i G) K b]
  change (1-b)*(A b+R b)=(1-b)*A b+(1-b)*R b
  ring

theorem off_thin_native_middle_prefix_host_eq (H i : ℕ) (G : Graph) (w : PrefixTrace H) :
    offTraceHostAt H i G w=longInjectiveAcceptedHostAt G w i := by
  induction H generalizing i G with
  | zero => cases i <;> rfl
  | succ H ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (advance G w.1) w.2

theorem off_thin_actual_middle_selected_guarded_integrated_bound (r L : ℕ) (base : Offer) :
    ∀ᶠ N : ℕ in atTop,∃ Q : ℕ→ℕ,∀ i≤lowerCommonSteps N,∀ q≥Q i,∀ d : ℕ,
      ∀ Select : Graph→DegreeGateHostMarkedObject→Prop,
        guardedHostMean (physicalCompleteOffers N) (offLongRootJointGuard r N)
          (fun G=>|∫ b in (0:ℝ)..1,(1-b)*offThinPhysicalMiddleDial N d q
            (longInjectiveMiddleLogCut N 10) G (Select G) (offShortReleaseActualGradient N base G) b|)
          i 0 (physicalCompleteGraph N)≤96*(N:ℝ)^(-6:ℝ) := by
  filter_upwards [off_thin_actual_middle_uniform_selection r L base] with N hPay
  obtain ⟨Q,hQ⟩ := hPay
  refine ⟨Q,?_⟩
  intro i hi q hq d Select
  let T := physicalCompleteOffers N
  let P := offLongRootJointGuard r N
  let G₀ := physicalCompleteGraph N
  let F (G : Graph) := offThinPhysicalMiddleDial N d q (longInjectiveMiddleLogCut N 10)
    G (Select G) (offShortReleaseActualGradient N base G)
  let B := 96*(N:ℝ)^(-6:ℝ)
  refine off_native_guarded_integrated_cost_bound T P F
    (fun G=>off_thin_physical_middle_dial_continuous N d q (longInjectiveMiddleLogCut N 10) G _ _)
    i 0 G₀ B ?_
  intro b hb
  refine (degree_gate_guarded_mean_mono_terminal T P _ (fun _=>B) i 0 G₀ (fun G hg=>?_)).trans ?_
  · exact hQ i hi q hq d G (by simpa only [Nat.zero_add] using hg) b hb (Select G)
  · exact degree_gate_guarded_mean_const_le T P B (by unfold B; positivity) i 0 G₀

theorem off_thin_actual_middle_selected_joint_path_bound (r L : ℕ) (base : Offer) :
    ∀ᶠ N : ℕ in atTop,∃ Q : ℕ→ℕ,∀ q : ℕ→ℕ,(∀ i,Q i≤q i) →
      ∀ (d : ℕ→ℕ) (Select : ℕ→Graph→DegreeGateHostMarkedObject→Prop)
        (w : PrefixTrace (lowerCommonSteps N)),
        traceGood (offLongRootJointGuard r N) 0 (physicalCompleteGraph N) w →
        |offThinNativeMiddlePath N q d base Select w|≤96*(N:ℝ)^(-4:ℝ) := by
  filter_upwards [off_thin_actual_middle_uniform_selection r L base,
    eventually_ge_atTop (12:ℕ)] with N hPrice hN
  obtain ⟨Q,hQ⟩ := hPrice
  refine ⟨Q,?_⟩
  intro q hq d Select w hw
  let M := Finset.Ico (actualCut (3/20:ℝ) N) (lowerCommonSteps N)
  let D := 96*(N:ℝ)^(-6:ℝ)
  let g (i : ℕ) := offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) w
  let F (i : ℕ) (b : ℝ) := offThinPhysicalMiddleDial N (d i) (q i) (longInjectiveMiddleLogCut N 10)
    (g i) (Select i (g i)) (offShortReleaseActualGradient N base (g i)) b
  have hD : 0≤D := by unfold D; positivity
  have hEach (i : ℕ) (hi : i∈M) : |∫ b in (0:ℝ)..1,(1-b)*F i b|≤D := by
    have hi' : i≤lowerCommonSteps N := (Finset.mem_Ico.mp hi).2.le
    have hg : offLongRootJointGuard r N i (g i) := by
      simpa only [g,off_thin_native_middle_prefix_host_eq,Nat.zero_add] using
        longInjective_accepted_stage_good (offLongRootJointGuard r N) 0 (physicalCompleteGraph N) w hw i hi'
    have hCont : Continuous (F i) :=
      off_thin_physical_middle_dial_continuous N (d i) (q i) (longInjectiveMiddleLogCut N 10)
        (g i) (Select i (g i)) (offShortReleaseActualGradient N base (g i))
    refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num : (0:ℝ)≤1)).trans ?_
    have hConst : IntervalIntegrable (fun _ : ℝ=>D) volume 0 1 :=
      continuous_const.intervalIntegrable _ _
    refine (intervalIntegral.integral_mono_on (by norm_num)
      (((continuous_const.sub continuous_id).mul hCont).abs.intervalIntegrable _ _)
      hConst ?_).trans_eq (by simp)
    intro b hb
    change |(1-b)*F i b| ≤ D
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hb.2)]
    exact (mul_le_mul_of_nonneg_right (show 1-b≤1 by linarith only [hb.1]) (abs_nonneg _)).trans
      (by simpa only [one_mul] using hQ i hi' (q i) (hq i) (d i) (g i) hg b hb (Select i (g i)))
  have hCardNat : M.card≤lowerCommonSteps N := by
    unfold M
    rw [Nat.card_Ico]
    exact Nat.sub_le _ _
  have hCard : (M.card:ℝ)≤(N:ℝ)^2 := by
    exact_mod_cast hCardNat.trans (longInjective_actual_shared_steps_le_square N hN)
  change |∑ i∈M,∫ b in (0:ℝ)..1,(1-b)*F i b|≤_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hEach).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hCard hD).trans_eq ?_
  have hN0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  unfold D
  calc
    _ = 96*((N:ℝ)^2*(N:ℝ)^(-6:ℝ)) := by ring
    _ = _ := by rw [←Real.rpow_natCast (N:ℝ) 2,←Real.rpow_add hN0]; norm_num

/-- Subtract exactly the archived clean positive history subtotal.
The difference keeps the non-clean or otherwise unselected native
middle atoms, on the identical depth schedule and accepted trace. -/
theorem off_thin_actual_middle_residue_joint_path_bound (r L : ℕ) (base : Offer) :
    ∀ᶠ N : ℕ in atTop,∃ Q : ℕ→ℕ,∀ q : ℕ→ℕ,(∀ i,Q i≤q i) →
      ∀ (d : ℕ→ℕ) (S : ℕ→Graph→DegreeGateHostMarkedObject→Prop)
        (w : PrefixTrace (lowerCommonSteps N)),
        traceGood (offLongRootJointGuard r N) 0 (physicalCompleteGraph N) w →
        |offThinNativeMiddlePath N q d base (fun _ _ _=>True) w-
          offThinArchivedCleanMiddlePath N q d base S w|≤96*(N:ℝ)^(-4:ℝ) := by
  filter_upwards [off_thin_actual_middle_selected_joint_path_bound r L base] with N hPay
  obtain ⟨Q,hQ⟩ := hPay
  refine ⟨Q,?_⟩
  intro q hq d S w hw
  rw [off_thin_native_middle_path_split_archived_and_residue N q d base S w,add_sub_cancel_left]
  exact hQ q hq d (fun i G z=>¬offThinAlreadyPaidMiddle N (d i) G (S i G) z) w hw

#print axioms off_thin_actual_middle_uniform_selection
#print axioms off_thin_actual_middle_selected_guarded_integrated_bound
#print axioms off_thin_native_middle_path_split_archived_and_residue
#print axioms off_thin_actual_middle_selected_joint_path_bound
#print axioms off_thin_actual_middle_residue_joint_path_bound
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
