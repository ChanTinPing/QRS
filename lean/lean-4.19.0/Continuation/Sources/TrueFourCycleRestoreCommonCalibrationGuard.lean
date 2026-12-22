module

public import TrueFourCycleRestoreHomogeneousFold
public import TrueFourCycleRestoreFiveResourceLaw
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.IntegerCut
open JSP960.CodegreeMomentAssembly JSP960.BookPrivateCavity.SameM
open scoped Topology Classical
noncomputable section

def restoreDeepForecastGood (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) : Bool :=
  decide (|nativePrefixMeanDensity n (host (physicalCompleteGraph n) w)-restoreNominalCenter n|
    <restoreSignedForecastRadius n*restoreNominalCenter n)

def restoreCommonGuard (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) : Bool :=
  higherOffNativeKeep n w && restoreDeepForecastGood n w

theorem restore_deep_forecast_tail :
    Tendsto (fun n=>prob (restorePrefixLaw n) (fun w=> !restoreDeepForecastGood n w)) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ=>(n:ℝ)^(-2:ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2)).comp tendsto_natCast_atTop_atTop
  have hT : Tendsto (fun n=>8*nativePrefixCenterRadius n+4*(n:ℝ)^(-2:ℝ)) atTop (𝓝 0) :=
    by simpa only [mul_zero,zero_add] using (restore_center_radius_tends_zero.const_mul 8).add (hN.const_mul 4)
  refine squeeze_zero' (Eventually.of_forall (fun n=>?_)) ?_ hT
  · unfold prob
    exact Finset.sum_nonneg (fun w hw=>mul_nonneg ((restorePrefixLaw n).weight_nonneg w hw)
      (by unfold bit; split <;> norm_num))
  · filter_upwards [restore_same_center_rank_tail] with n h
    have hEq : (fun w=> !restoreDeepForecastGood n w) = fun w=>decide
        (4*nativePrefixCenterRadius n*restoreNominalCenter n≤
          |nativePrefixMeanDensity n (host (physicalCompleteGraph n) w)-restoreNominalCenter n|) := by
      funext w
      simp [restoreDeepForecastGood,restoreSignedForecastRadius,←decide_not]
      exact Bool.decide_congr Iff.rfl
    rw [hEq]
    exact h

theorem restore_actual_common_guard_negligible :
    Tendsto (fun n=>prob (restorePrefixLaw n) (fun w=> !restoreCommonGuard n w)) atTop (𝓝 0) := by
  have hT := higher_off_actual_native_keep_negligible.add restore_deep_forecast_tail
  rw [zero_add] at hT
  refine squeeze_zero' (Eventually.of_forall (fun n=>?_))
    (Eventually.of_forall fun n=>?_) hT
  · unfold prob
    exact Finset.sum_nonneg (fun w hw=>mul_nonneg ((restorePrefixLaw n).weight_nonneg w hw)
      (by unfold bit; split <;> norm_num))
  · simp only [restoreCommonGuard,Bool.not_and]
    exact finite_prob_or_bound (restorePrefixLaw n)
      (fun w=> !higherOffNativeKeep n w) (fun w=> !restoreDeepForecastGood n w)

theorem eventually_restore_nominal_center_local_calibration :
    ∀ᶠ n : ℕ in atTop,∀ w : PrefixTrace (lowerCommonSteps n),restoreCommonGuard n w=true →
      let b := nativePrefixMeanDensity n (host (physicalCompleteGraph n) w)
      let p := t4CutP n
      let Q := benchmark (lowerCommonD n) 1
      0≤b ∧ b≤2*p*Q := by
  let r := restoreSignedForecastRadius
  have hr0 : Tendsto r atTop (𝓝 0) := by
    have h := restore_center_radius_tends_zero.const_mul (4:ℝ)
    simp only [mul_zero] at h
    exact h
  have hi : Tendsto (fun n=>(lowerCommonD n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp restore_cut_density_tends_top
  have hi' : Tendsto (fun n=>(2*lowerCommonD n)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_inv_rev,mul_comm,mul_zero,zero_mul] using hi.const_mul (2:ℝ)⁻¹
  have hδ := (hr0.const_mul 2).add hi'
  rw [mul_zero,zero_add] at hδ
  filter_upwards [hr0.eventually_le_const zero_lt_one,hδ.eventually_le_const zero_lt_one,
    native_terminal_integer_bounds,eventually_ge_atTop (12:ℕ)] with n hr1 hδ hNum hn
  intro w hw b p Q
  have h0 : 0≤r n := by unfold r restoreSignedForecastRadius nativePrefixCenterRadius; positivity
  have hBoth := hw
  simp only [restoreCommonGuard,Bool.and_eq_true] at hBoth
  have hF := hBoth.2
  have hClose : |b-restoreNominalCenter n|≤r n*restoreNominalCenter n := (of_decide_eq_true hF).le
  obtain ⟨hB,hRel⟩ := restore_forecast_relative_to_cut n hn b (r n) h0 hr1 hNum.1 hClose
  have hp : 0<p := (restore_cut_fraction_bounds n hn).2.1
  have hD : 0<lowerCommonD n := by linarith only [hNum.1]
  have hQ : 0<Q := benchmark_pos hD.le (by norm_num : (0:ℝ)≤1)
  change 0≤b/Q at hB
  change |b/Q-p|≤(2*r n+(2*lowerCommonD n)⁻¹)*p at hRel
  change 2*r n+(2*lowerCommonD n)⁻¹≤1 at hδ
  have hB0 := mul_nonneg hB hQ.le
  rw [div_mul_cancel₀ b hQ.ne'] at hB0
  refine ⟨hB0,(div_le_iff₀ hQ).mp ?_⟩
  have h := (le_abs_self (b/Q-p)).trans hRel
  have hh := mul_le_mul_of_nonneg_right hδ hp.le
  linarith only [h.trans hh]

end
end JSP960.TrueFourCycle
