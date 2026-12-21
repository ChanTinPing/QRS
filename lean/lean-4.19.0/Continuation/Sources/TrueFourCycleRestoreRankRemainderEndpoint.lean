module

public import TrueFourCycleRestoreAmplitudeLower
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set Finset JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.CodegreeMomentAssembly JSP960.RemovalProcess
open scoped Topology Classical
noncomputable section

/-- This is the only raw runner duty left after the clean positive diamond term.
    The allowance is in raw ordered units at the nominal capacity, with the
    actual forecasting center still inside restoreOrderedRaw. -/
def restoreRawResidualBad (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) : Bool :=
  let g := host (physicalCompleteGraph n) w
  decide (restoreOrderedRaw n g <
    2*restoreDiamondCount (n:=n) g*restoreHomogeneousDiamondAmplitude (lowerCommonD n) -
      restoreOrderedCapacity n (restoreNominalCenter n)/120)

theorem restore_raw_bad_of_residual_tail {a : ℝ} (ha : 0<a) (haΓ : a<canonicalBFLGamma)
    (hRes : Tendsto (fun n=>prob (restorePrefixLaw n) (restoreRawResidualBad n)) atTop (𝓝 0)) :
    Tendsto (fun n=>prob (restorePrefixLaw n) (restoreRawBad n)) atTop (𝓝 0) := by
  let cBad (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) := decide
    ((1/1000:ℝ)≤|restoreDiamondCount (n:=n) (host (physicalCompleteGraph n) w)/restoreDiamondNorm n-1|)
  have hC : Tendsto (fun n=>prob (restorePrefixLaw n) (cBad n)) atTop (𝓝 0) :=
    restore_actual_prefix_diamond_whp ha haΓ (1/1000) (by norm_num)
  have hUp : Tendsto (fun n=>prob (restorePrefixLaw n) (cBad n)+
      prob (restorePrefixLaw n) (restoreRawResidualBad n)) atTop (𝓝 0) := by
    simpa only [zero_add] using hC.add hRes
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp
  · exact Eventually.of_forall (fun n=>by
      unfold prob
      apply sum_nonneg
      intro w hw
      apply mul_nonneg ((restorePrefixLaw n).weight_nonneg w hw)
      unfold bit
      split <;> norm_num)
  · filter_upwards [eventually_restore_actual_homogeneous_amplitude_lower,eventually_ge_atTop (12:ℕ)]
      with n hA hn
    have hP : 0<t4CutP n := (restore_cut_fraction_bounds n hn).2.1
    have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hM : 0<restoreDiamondNorm n := by unfold restoreDiamondNorm; positivity
    refine (prob_mono_on _ _ (fun w=>cBad n w || restoreRawResidualBad n w) (fun w _ hw=>?_)).trans ?_
    · let g := host (physicalCompleteGraph n) w
      let X := restoreDiamondCount (n:=n) g
      let M := restoreDiamondNorm n
      let Amp := restoreHomogeneousDiamondAmplitude (lowerCommonD n)
      let Cap := restoreOrderedCapacity n (restoreNominalCenter n)
      have hw' : restoreOrderedRaw n g<((8/3:ℝ)-1/60)*Cap := of_decide_eq_true hw
      by_cases hbad : (1/1000:ℝ)≤|X/M-1|
      · have hB : cBad n w=true := decide_eq_true hbad
        simp only [hB,Bool.true_or]
      · have hh := (abs_lt.mp (lt_of_not_ge hbad)).1
        have hCount : (999/1000:ℝ)*M≤X :=
          (le_div_iff₀ hM).mp (by linarith only [hh])
        have hR : restoreOrderedRaw n g < 2*X*Amp-Cap/120 := by
          apply lt_of_not_ge
          intro hE
          exact (not_lt_of_ge (restore_raw_lower_of_shape_budget n hn _ _ _ _ hCount hA le_rfl hE)) hw'
        have hr : restoreRawResidualBad n w=true := decide_eq_true hR
        simp only [hr,Bool.or_true]
    · exact finite_prob_or_bound (restorePrefixLaw n) (cBad n) (restoreRawResidualBad n)

theorem restore_literal_prefix_threshold_of_residual {a : ℝ} (ha : 0<a) (haΓ : a<canonicalBFLGamma)
    (hRes : Tendsto (fun n=>prob (restorePrefixLaw n) (restoreRawResidualBad n)) atTop (𝓝 0)) :
    Tendsto (fun n=>prob (restorePrefixLaw n) (fun w=>decide
      (prefixNaturalRestore n (host (physicalCompleteGraph n) w)<(13/5:ℝ)))) atTop (𝓝 0) :=
  restore_literal_prefix_threshold_of_raw (restore_raw_bad_of_residual_tail ha haΓ hRes)

end
end JSP960.TrueFourCycle
