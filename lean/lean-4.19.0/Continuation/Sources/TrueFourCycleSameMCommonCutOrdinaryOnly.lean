module

public import TrueFourCycleSameMNormalizedSectorFacade
public import TrueFourCycleRestoreActualCalibrationRoster
public import TrueFourCycleAdjacentNativeLocalBoxAllTail
public import TrueFourCycleHigherOffNativeAllBinsEndpoint
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset Set JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.GlobalRankLaw
open JSP960.CodegreeMomentAssembly
open scoped Topology Classical BigOperators
noncomputable section

/-- One common accepted-cut normalized facade for the same-edge-count
    TV comparison. The only outstanding stochastic input in this
    statement is a one-sided limit on the literal independent OFF
    sector. Neither its approximate private field nor the realized
    terminal center is assumed in this interface. -/
theorem actual_static_sameM_TV_one_of_common_cut_ordinary_off
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (hOrd : Tendsto (fun n=>prob
      (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=>decide (prefixIndependentOffNormalized n (host (physicalCompleteGraph n) w)< -(1/2:ℝ))))
      atTop (𝓝 0)) :
    Tendsto (fun i=>nativeSameMTV (W i)) atTop (𝓝 1) := by
  have hA0 := native_adjacent_true_local_box_tail (1/50:ℝ) (by norm_num)
  have hA : Tendsto (fun n=>prob
      (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=>decide (prefixAdjacentTrueNormalized n (host (physicalCompleteGraph n) w)< -(1/50:ℝ))))
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall (fun n=>?_)) ?_ hA0
    · unfold prob
      refine sum_nonneg fun w hw=>mul_nonneg
        ((prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)).weight_nonneg w hw) ?_
      unfold bit
      split <;> norm_num
    · apply Eventually.of_forall
      intro n
      apply prob_mono_on
      intro w _ hw
      have h : prefixAdjacentTrueNormalized n (host (physicalCompleteGraph n) w)< -(1/50:ℝ) :=
        of_decide_eq_true hw
      apply decide_eq_true
      simpa only [neg_neg] using (neg_le_neg h.le).trans (neg_le_abs _)
  exact higher_off_actual_sameM_one_sided hInf (13/5) (-(1/2:ℝ)-(1/50)) (-(1/50))
    (by norm_num) original_jsp960_restore_at_least_thirteen_fifths
    (sameM_prefix_ordinary_adjacent_lower_tail (-(1/2)) (-(1/50)) hOrd hA)
    (higher_off_native_normalized_lower_tail (1/50) (by norm_num))

theorem actual_static_sameM_TV_one_of_rank_ordinary_off
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (hOrd : Tendsto (fun n=>prob (actualRankLaw (physicalCompleteOffers n))
      (fun r=>decide (prefixIndependentOffNormalized n (t4ActualPrefixHost n r)< -(1/2:ℝ))))
      atTop (𝓝 0)) :
    Tendsto (fun i=>nativeSameMTV (W i)) atTop (𝓝 1) :=
  actual_static_sameM_TV_one_of_common_cut_ordinary_off hInf
    (hOrd.congr fun n=>sameM_native_prefix_independent_rank_tail_eq n (-(1/2:ℝ)))

end
end JSP960.TrueFourCycle
