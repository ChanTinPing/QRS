module

public import TrueFourCycleEffectiveSignedResourceProxyPathShortWheelUnion
public import BookPrivateCavitySameMStaticPositiveRootTemplateTransfer
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Filter MeasureTheory JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.Actual
open scoped BigOperators Classical Topology
noncomputable section

/-- One high-probability good event for the true uniform rank prefix,
not merely an estimate in a substitute smooth graph. The event is
intersected with the actual accepted good trace exactly once. -/
theorem effective_proxy_short_wheel_actual_rank_tail
    (s : Finset ℕ) {a v : ℝ} (ha : 0<a) (hv : 0<v) :
    Tendsto (fun n : ℕ=>prob (actualRankLaw (physicalCompleteOffers n)) (fun r=>
      decide (traceGood (t4ActualGood n a) 0 (physicalCompleteGraph n) (t4ActualPrefixTrace n r) ∧
        ∃ k∈s,(n:ℝ)^v*(n:ℝ)*(lowerCommonD n)^(k+3)≤
          effectiveCountOccupiedWheels n k (t4ActualPrefixHost n r)))) atTop (𝓝 0) := by
  have hLim : Tendsto (fun n : ℕ=>2*(s.card:ℝ)*(n:ℝ)^(-v)) atTop (𝓝 0) := by
    have H := ((tendsto_rpow_neg_atTop hv).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (2*(s.card:ℝ))
    simpa only [mul_zero,Function.comp_apply] using H
  apply squeeze_zero' _ _ hLim
  · exact Filter.Eventually.of_forall fun n=>by
      unfold prob
      exact sum_nonneg fun r hr=>mul_nonneg ((actualRankLaw _).weight_nonneg r hr)
        (by unfold bit;split <;> norm_num)
  · filter_upwards [effective_proxy_short_wheel_union_eventually s ha,eventually_ge_atTop (1:ℕ)]
      with n hN hn
    have hp : 0<(n:ℝ)^v := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<n by omega)) _
    let P (G : Graph) : Prop := ∃ k∈s,(n:ℝ)^v*(n:ℝ)*(lowerCommonD n)^(k+3)≤effectiveCountOccupiedWheels n k G
    have hEq := t4_prefix_guarded_event_exact n (t4ActualGood n a) P
    change prob (actualRankLaw (physicalCompleteOffers n)) (fun r=>
      decide (traceGood (t4ActualGood n a) 0 (physicalCompleteGraph n) (t4ActualPrefixTrace n r) ∧
        P (t4ActualPrefixHost n r))) ≤ _
    have hUp : guardedHostMean (physicalCompleteOffers n) (t4ActualGood n a)
        (fun G=>@ite ℝ (P G) (Classical.propDecidable _) 1 0)
        (lowerCommonSteps n) 0 (physicalCompleteGraph n) ≤ 2*(s.card:ℝ)/(n:ℝ)^v := by
      convert hN ((n:ℝ)^v) hp using 2
      funext G
      dsimp only [P]
      split <;> simp_all
    have hScalar : 2*(s.card:ℝ)/(n:ℝ)^v=2*(s.card:ℝ)*(n:ℝ)^(-v) := by
      rw [Real.rpow_neg (by positivity : 0≤(n:ℝ))]
      ring
    convert (hEq.le.trans hUp).trans_eq hScalar using 2
    funext r
    exact congrArg (fun d : Decidable
      (traceGood (t4ActualGood n a) 0 (physicalCompleteGraph n) (t4ActualPrefixTrace n r) ∧
        P (t4ActualPrefixHost n r))=>@decide _ d) (Subsingleton.elim _ _)

#print axioms effective_proxy_short_wheel_actual_rank_tail
end
end JSP960.TrueFourCycle
