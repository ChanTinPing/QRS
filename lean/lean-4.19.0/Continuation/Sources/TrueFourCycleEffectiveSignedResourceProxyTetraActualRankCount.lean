module

public import TrueFourCycleEffectiveSignedResourceProxyTetraActualWheelTail
public import BookPrivateCavitySameMStaticPositiveRootTemplateTransfer
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival.Timeline
open Set Filter Finset JSP960.CodegreeMomentAssembly
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.Actual JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookPrivateCavity.SameM
open scoped Classical BigOperators Topology
noncomputable section

/-- The production tetra roster count gate is evaluated on the exact
actual rank and prefix. This does not use a pointwise K4 upper for
each seed, and its Markov failure has no phase or time union. -/
theorem effective_proxy_tetra_actual_rank_count_small
    {a v : ℝ} (ha : 0<a) (hv : 0<v) :
    Tendsto (fun n : ℕ=>prob (actualRankLaw (physicalCompleteOffers n)) (fun r=>
      decide (traceGood (t4ActualGood n a) 0 (physicalCompleteGraph n) (t4ActualPrefixTrace n r) ∧
        (n:ℝ)^v*(n:ℝ)*(lowerCommonD n)^3 ≤
          ((effectiveProxyTetraOccupiedTuples n
            (liveProposals (physicalCompleteOffers n) (t4ActualPrefixHost n r))
            (t4ActualPrefixHost n r)).card:ℝ)))) atTop (𝓝 0) := by
  have hLim : Tendsto (fun n : ℕ=>2*(n:ℝ)^(-v)) atTop (𝓝 0) := by
    have H := ((tendsto_rpow_neg_atTop hv).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (2:ℝ)
    simpa only [mul_zero,Function.comp_apply] using H
  apply squeeze_zero' _ _ hLim
  · exact Eventually.of_forall fun n=>by
      unfold prob
      exact sum_nonneg fun r hr=>mul_nonneg ((actualRankLaw _).weight_nonneg r hr)
        (by unfold bit;split <;> norm_num)
  · filter_upwards [effective_proxy_tetra_actual_tuple_prefix_tail_eventually ha,
      eventually_ge_atTop (1:ℕ)] with n hN hn
    have hpos : 0<(n:ℝ)^v := Real.rpow_pos_of_pos
      (by exact_mod_cast (show 0<n by omega)) _
    let P (G : Graph) : Prop := (n:ℝ)^v*(n:ℝ)*(lowerCommonD n)^3 ≤
      ((effectiveProxyTetraOccupiedTuples n (liveProposals (physicalCompleteOffers n) G) G).card : ℝ)
    have hEq := t4_prefix_guarded_event_exact n (t4ActualGood n a) P
    change prob (actualRankLaw (physicalCompleteOffers n)) (fun r=>
      decide (traceGood (t4ActualGood n a) 0 (physicalCompleteGraph n) (t4ActualPrefixTrace n r) ∧
        P (t4ActualPrefixHost n r))) ≤ _
    rw [hEq]
    exact (hN ((n:ℝ)^v) hpos).trans_eq (by
      rw [Real.rpow_neg (by positivity : 0≤(n:ℝ))];ring)

#print axioms effective_proxy_tetra_actual_rank_count_small
end
end JSP960.TrueFourCycle
