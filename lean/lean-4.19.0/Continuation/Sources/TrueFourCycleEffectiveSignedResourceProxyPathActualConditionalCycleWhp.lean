module

public import TrueFourCycleEffectiveSignedResourceProxyPathActualConditionalCycleAtGoodRank
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset Matrix MeasureTheory JSP960.CodegreeMomentAssembly
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators Topology Matrix
noncomputable section

/-- The four good-rank inputs are paid on one literal original rank law.
The result concerns only the independent-marginal sector. -/
theorem effective_proxy_actual_conditional_cycle_whp
    {v : ℝ} (hv : 0 < v) (hvε : v ≤ canonicalBFLGamma/10000) :
    ∃ W r : ℕ, ∃ C > 0,
      Tendsto (fun n : ℕ => prob (actualRankLaw (physicalCompleteOffers n))
        (fun ξ => decide (effectiveProxyConditionalCycleRankBad n r W v C ξ))) atTop (𝓝 0) ∧
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ ξ : ActualRank (physicalCompleteOffers n),
        ¬effectiveProxyConditionalCycleRankBad n r W v C ξ →
        ∀ base : Offer,
          let h := t4ActualPrefixTrace n ξ
          let q := nativeC4PrefixPredictedDensity n ξ
          signedC4 (signedCenter (nativePrefixGradientField n (rawProxyHost n h) base) q)
            - ε*(n:ℝ)^(3/2:ℝ) ≤
          signedC4 (signedCenter (effectiveProxyActualConditionalMatrix n h) q) := by
  classical
  obtain ⟨W,r,C,hC,hMain,hGrad,hAt⟩ := effective_proxy_conditional_cycle_at_good_rank hv hvε
  refine ⟨W,r,C,hC,?_,hAt⟩
  let f₁ (n : ℕ) := 7*(n:ℝ)^(-1:ℝ)
  let f₂ (n : ℕ) := 8*nativePrefixCenterRadius n
  let f₃ (n : ℕ) := 6*(n:ℝ)^(-2:ℝ)
  let s (n : ℕ) := prob (actualRankLaw (physicalCompleteOffers n))
    (fun ξ => decide ((n:ℝ)^(-99/200:ℝ) < |nativeC4PrefixPredictedDensity n ξ|))
  have hcast := (tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have h₁ : Tendsto f₁ atTop (𝓝 0) := by
    simpa only [f₁, mul_zero, Function.comp_apply] using
      (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1)).comp hcast).const_mul 7)
  have h₂ : Tendsto f₂ atTop (𝓝 0) := by
    have H := (((tendsto_rpow_neg_atTop (div_pos terminalUniformDegreeExponent_pos
      (by norm_num : (0:ℝ)<2))).comp hcast).const_mul (8:ℝ))
    simpa only [f₂, nativePrefixCenterRadius, mul_zero, Function.comp_apply] using H
  have h₃ : Tendsto f₃ atTop (𝓝 0) := by
    simpa only [f₃, mul_zero, Function.comp_apply] using
      (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2)).comp hcast).const_mul 6)
  have h₄ : Tendsto s atTop (𝓝 0) := effective_proxy_prefix_forecast_center_cap_small
  have H := hMain.add (((h₁.add h₂).add h₃).add h₄)
  simp only [add_zero] at H
  apply squeeze_zero' _ _ H
  · exact Eventually.of_forall fun n => by
      unfold prob
      exact sum_nonneg fun ξ hξ => mul_nonneg ((actualRankLaw _).weight_nonneg ξ hξ)
        (by unfold bit; split <;> norm_num)
  · filter_upwards [hGrad,effective_proxy_conditional_degree_failure_rank] with n hGrad hDeg
    let badPrivate (ξ : ActualRank (physicalCompleteOffers n)) :=
      decide (effectiveProxyActualPrivateRankBad n r W v ξ)
    let badGradient (ξ : ActualRank (physicalCompleteOffers n)) :=
      decide (∃ (base : Offer) (u w : Fin n), C*Real.sqrt (n:ℝ)*nativePrefixCenterRadius n <
        |nativeC4LeftGradient n ξ base u w|)
    let badDegree (ξ : ActualRank (physicalCompleteOffers n)) :=
      decide ((n:ℝ)^(-2:ℝ) < effectiveProxyConditionalDegreeFailure n (t4ActualPrefixTrace n ξ))
    let badCenter (ξ : ActualRank (physicalCompleteOffers n)) :=
      decide ((n:ℝ)^(-99/200:ℝ) < |nativeC4PrefixPredictedDensity n ξ|)
    have hEvent : (fun ξ => decide (effectiveProxyConditionalCycleRankBad n r W v C ξ)) =
        fun ξ => badPrivate ξ || (badGradient ξ || (badDegree ξ || badCenter ξ)) := by
      funext ξ
      apply Bool.eq_iff_iff.mpr
      simp only [badPrivate,badGradient,badDegree,badCenter,Bool.or_eq_true_iff,decide_eq_true_eq]
      rfl
    rw [hEvent]
    refine (finite_prob_or_bound _ _ _).trans (add_le_add_right ?_ _)
    refine le_trans (b:=(f₁ n + f₂ n + 4*(n:ℝ)^(-2:ℝ)) + (2*(n:ℝ)^(-2:ℝ)+s n))
      ((finite_prob_or_bound _ _ _).trans (add_le_add hGrad ?_)) ?_
    · exact (finite_prob_or_bound _ _ _).trans (add_le_add_left hDeg _)
    · unfold f₁ f₂ f₃ s
      exact le_of_eq (by ring)

end
end JSP960.TrueFourCycle
