module

public import TrueFourCycleRestoreOrderedCoefficient
public import BookJointSurvivalNormalizedMax
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set Finset JSP960.TerminalDegreeAdaptive JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.CodegreeMomentAssembly JSP960.RemovalProcess
open scoped Topology Classical
noncomputable section

def restoreRawBad (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) : Bool :=
  decide (restoreOrderedRaw n (host (physicalCompleteGraph n) w) <
    ((8/3:ℝ)-1/60)*restoreOrderedCapacity n (restoreNominalCenter n))

theorem restore_scaled_radius_tendsto_zero :
    Tendsto (fun n=>4*nativePrefixCenterRadius n) atTop (𝓝 0) := by
  have hp : 0<terminalUniformDegreeExponent/2 := half_pos terminalUniformDegreeExponent_pos
  have h : Tendsto nativePrefixCenterRadius atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hp).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  simpa only [mul_zero] using h.const_mul (4:ℝ)

theorem restore_forecast_bad_tendsto_zero :
    Tendsto (fun n=>prob (restorePrefixLaw n) (fun w=>decide
      (restoreNominalCenter n/400 <
        |nativePrefixMeanDensity n (host (physicalCompleteGraph n) w)-restoreNominalCenter n|))) atTop (𝓝 0) := by
  let bad (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) := decide
    (restoreNominalCenter n/400 <
      |nativePrefixMeanDensity n (host (physicalCompleteGraph n) w)-restoreNominalCenter n|)
  have hR : Tendsto nativePrefixCenterRadius atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (half_pos terminalUniformDegreeExponent_pos)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hPow := ((tendsto_rpow_neg_atTop (show (0:ℝ)<2 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (4:ℝ)
  have hUp : Tendsto (fun n : ℕ=>8*nativePrefixCenterRadius n+4*(n:ℝ)^(-2:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero,add_zero] using (hR.const_mul (8:ℝ)).add hPow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp
  · exact Eventually.of_forall (fun n=>by
      unfold prob
      exact sum_nonneg (fun w hw=>mul_nonneg
        ((restorePrefixLaw n).weight_nonneg w hw) (by
          unfold bit
          split <;> norm_num)))
  · filter_upwards [restore_same_center_rank_tail,eventually_ge_atTop (12:ℕ),
      restore_scaled_radius_tendsto_zero.eventually (Iio_mem_nhds (show (0:ℝ)<1/400 by norm_num))]
      with n hC hn hR
    have hb : 0<restoreNominalCenter n := by
      rw [restore_nominal_center_sqrt n (by omega)]
      positivity
    refine (prob_mono_on _ (bad n) _ (fun w _ hw=>?_)).trans hC
    have he : restoreNominalCenter n/400 <
        |nativePrefixMeanDensity n (host (physicalCompleteGraph n) w)-restoreNominalCenter n| :=
      of_decide_eq_true hw
    apply decide_eq_true
    have hR' : 4*nativePrefixCenterRadius n<(1/400:ℝ) := hR
    refine (mul_le_mul_of_nonneg_right hR'.le hb.le).trans ?_
    linarith only [he]

/-- Finish the literal same-M restoration threshold once the one remaining
    *raw restoration* lower tail (not an independent OFF claim) is paid. -/
theorem restore_literal_prefix_threshold_of_raw
    (h : Tendsto (fun n=>prob (restorePrefixLaw n) (restoreRawBad n)) atTop (𝓝 0)) :
    Tendsto (fun n=>prob (restorePrefixLaw n) (fun w=>decide
      (prefixNaturalRestore n (host (physicalCompleteGraph n) w)<(13/5:ℝ)))) atTop (𝓝 0) := by
  let b (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) := decide
    (restoreNominalCenter n/400 <
      |nativePrefixMeanDensity n (host (physicalCompleteGraph n) w)-restoreNominalCenter n|)
  have hh : Tendsto (fun n=>prob (restorePrefixLaw n) (b n) +
      prob (restorePrefixLaw n) (restoreRawBad n)) atTop (𝓝 0) := by
    simpa only [zero_add] using restore_forecast_bad_tendsto_zero.add h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · exact Eventually.of_forall (fun n=>by
      unfold prob
      apply sum_nonneg
      intro w hw
      apply mul_nonneg ((restorePrefixLaw n).weight_nonneg w hw)
      unfold bit
      split <;> norm_num)
  · filter_upwards [eventually_ge_atTop (4:ℕ)] with n hn
    refine (prob_mono_on _ _ (fun w=>b n w || restoreRawBad n w) (fun w _ hw=>?_)).trans ?_
    · let g := host (physicalCompleteGraph n) w
      have hBad : prefixNaturalRestore n g<(13/5:ℝ) := of_decide_eq_true hw
      by_cases hB : restoreNominalCenter n / 400 <
          |nativePrefixMeanDensity n g - restoreNominalCenter n|
      · have hb : b n w=true := decide_eq_true hB
        simp only [hb,Bool.true_or]
      · have hr : restoreRawBad n w=true := decide_eq_true
          (lt_of_not_ge (fun hR=> (not_lt_of_ge
            (restore_prefix_gap_of_raw n hn g (le_of_not_gt hB) hR)) hBad))
        simp only [hr,Bool.or_true]
    · exact finite_prob_or_bound (restorePrefixLaw n) (b n) (restoreRawBad n)

end
end JSP960.TrueFourCycle
