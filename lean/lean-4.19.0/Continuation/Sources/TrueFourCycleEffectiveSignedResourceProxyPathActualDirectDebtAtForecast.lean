module

public import TrueFourCycleEffectiveSignedResourceProxyPathActualConditionalCycleSectorBudget
public import TrueFourCycleEffectiveSignedResourceProxyPathActualForecastDirectEnvelope
public import TrueFourCycleIndependentTwoSidedSectorJoin
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset Matrix MeasureTheory JSP960.CodegreeMomentAssembly
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.GlobalRankLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators Topology Matrix
noncomputable section

/-- Narrow compatibility only: the older raw-runtime matrix at t=1 and
the new conditional row matrix agree on every coordinate after centering. -/
theorem effective_proxy_centered_actual_is_natural_on
    (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) (p : ℝ) :
    signedCenter (effectiveProxyActualConditionalMatrix n h) p =
      nativeIndependentOnMatrix n h p := by
  classical
  funext u v
  by_cases huv : u = v
  · subst v
    simp [signedCenter,nativeIndependentOnMatrix,two_side_physical_matrix_diag,effectiveProxyActualConditionalMatrix,mean,pind]
  · rw [native_independent_on_matrix_apply n h p u v huv]
    simp only [signedCenter,effectiveProxyActualConditionalMatrix,ne_eq,huv,ite_false,sub_zero,not_false_eq_true,true_and]
    rfl

theorem effective_proxy_direct_signed_debt_le_literal
    (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) (p : ℝ) :
    |nativeC4DirectIndependentDebt n (physicalCompleteOffers n) (rawProxyHost n h) p|
      ≤ nativeDirectLiteralProductDebt n p h := by
  unfold nativeC4DirectIndependentDebt
  rw [effective_proxy_independent_on_is_conditional_cycle,
    effective_proxy_centered_actual_is_natural_on,abs_sub_comm]
  exact native_independent_on_matrix_to_off_debt n h p

/-- Uniform-in-center debt lets us evaluate at the actual prefix forecast.
In particular this proof does not move a suffix-dependent center through
the conditional expectation. -/
theorem effective_proxy_actual_direct_debt_forecast_small (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => prob (actualRankLaw (physicalCompleteOffers n)) (fun ξ => decide
      (ε*(n:ℝ)^(3/2:ℝ) < |nativeC4DirectIndependentDebt n (physicalCompleteOffers n)
        (rawProxyHost n (t4ActualPrefixTrace n ξ)) (nativeC4PrefixPredictedDensity n ξ)|)))
      atTop (𝓝 0) := by
  classical
  let T := physicalCompleteOffers
  let F (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) := decide
    (∃ p∈Set.Icc (0:ℝ) (nativeDirectDensityEnvelope 4 n),
      ε*(n:ℝ)^(3/2:ℝ) < nativeDirectLiteralProductDebt n p h)
  let A (n : ℕ) := prob (prefixLaw (T n) (lowerCommonSteps n) (physicalCompleteGraph n)) (F n)
  let B (n : ℕ) := prob (actualRankLaw (T n)) (fun ξ => decide
    (nativeC4PrefixPredictedDensity n ξ ∉ Set.Icc (0:ℝ) (nativeDirectDensityEnvelope 4 n)))
  have hA : Tendsto A atTop (𝓝 0) := original_jsp960_late_independent_debt_o_n32 4 ε (by norm_num) hε
  have hB : Tendsto B atTop (𝓝 0) := effective_proxy_prefix_forecast_direct_envelope_small
  have hLim := hA.add hB
  simp only [add_zero] at hLim
  apply squeeze_zero' _ _ hLim
  · exact Eventually.of_forall fun n => by
      unfold prob
      exact sum_nonneg fun ξ hξ => mul_nonneg ((actualRankLaw _).weight_nonneg ξ hξ)
        (by unfold bit; split <;> norm_num)
  · apply Eventually.of_forall
    intro n
    have hRank : prob (actualRankLaw (T n)) (fun ξ => F n (t4ActualPrefixTrace n ξ)) = A n := by
      unfold A
      exact rank_accepted_prefix_probability (T n) (lowerCommonSteps n) (physicalCompleteGraph n)
        (completeInitial_nodup n) (F n)
    rw [←hRank]
    refine (prob_mono_on _ _ _ ?_).trans (finite_prob_or_bound _ _ _)
    intro ξ _ hBad
    let h := t4ActualPrefixTrace n ξ
    let q := nativeC4PrefixPredictedDensity n ξ
    by_cases hq : q∈Set.Icc (0:ℝ) (nativeDirectDensityEnvelope 4 n)
    · apply Bool.or_eq_true_iff.mpr
      left
      exact decide_eq_true ⟨q,hq,(of_decide_eq_true hBad).trans_le
        (effective_proxy_direct_signed_debt_le_literal n h q)⟩
    · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true hq))

end
end JSP960.TrueFourCycle
