module

public import TrueFourCycleEffectiveSignedResourceProxyPathActualRankRawHistoryGate
public import TrueFourCycleNativeTerminalGuardProbability
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset MeasureTheory JSP960.CodegreeMomentAssembly
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators Topology
noncomputable section

/-- All bad gates for the actual global/private endpoint. The disjunction
is on the literal accepted rank: no surrogate host law or independence
of stochastic guards is introduced. -/
def effectiveProxyActualPrivateRankBad (n r W : ℕ) (v : ℝ)
    (ξ : ActualRank (physicalCompleteOffers n)) : Prop :=
  let h := t4ActualPrefixTrace n ξ
  let g := physicalCompleteGraph n
  ¬traceGood (t4ActualGood n nativeC4CutA) 0 g h ∨
  ¬traceGood (degreeGateStrongPrefix n r nativeC4CutA) 0 g h ∨
  ¬traceGood (nativeC4Strong n) 0 g h ∨
  effectiveProxySignedRankBad n W nativeC4CutA v ξ ∨
  (n:ℝ)^(7/8:ℝ)<nativeRawProxyErrorAmount n h

/-- Fixed r comes from the real accepted process's triple/row guard,
before the limit. The raw-history Markov guard uses precisely the same
rank, and the three stopped physical counting costs come from hR. -/
theorem effective_proxy_actual_private_rank_bad_small {v : ℝ} {W r : ℕ}
    (hR : Tendsto (fun n : ℕ=>prob (actualRankLaw (physicalCompleteOffers n))
      (fun ξ=>decide (effectiveProxySignedRankBad n W nativeC4CutA v ξ))) atTop (𝓝 0))
    (hS : ∀ᶠ n : ℕ in atTop,
      let T := physicalCompleteOffers n
      let H := lowerCommonSteps n
      let G := physicalCompleteGraph n
      prob (actualRankLaw T) (fun u=>actualRankGate T H G (t4ActualGood n nativeC4CutA) u &&
        !actualRankGate T H G (degreeGateStrongPrefix n r nativeC4CutA) u)≤2*(n:ℝ)^(-1:ℝ)) :
      Tendsto (fun n : ℕ=>prob (actualRankLaw (physicalCompleteOffers n))
        (fun ξ=>decide (effectiveProxyActualPrivateRankBad n r W v ξ))) atTop (𝓝 0) := by
  classical
  have ha := native_c4_cut_a_pos
  have hγ : nativeC4CutA<canonicalBFLGamma := by
    norm_num [nativeC4CutA,canonicalBFLError,canonicalBFLGamma,canonicalBFLM]
  let f (n : ℕ) := prob (actualRankLaw (physicalCompleteOffers n))
    (fun ξ=>decide (effectiveProxySignedRankBad n W nativeC4CutA v ξ))
  have hP₁ : Tendsto (fun n : ℕ=>(n:ℝ)^(-1:ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hP₂ : Tendsto (fun n : ℕ=>(n:ℝ)^(-(1/8):ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/8)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hUpper : Tendsto (fun n : ℕ=>8*(n:ℝ)^(-1:ℝ)+f n+2946*(n:ℝ)^(-(1/8):ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_add] using ((hP₁.const_mul 8).add hR).add (hP₂.const_mul 2946)
  refine squeeze_zero' ?_ ?_ hUpper
  · exact Eventually.of_forall fun n=>by
      unfold prob
      exact sum_nonneg fun ξ hξ=>mul_nonneg ((actualRankLaw _).weight_nonneg ξ hξ)
        (by dsimp only [bit]; split <;> norm_num)
  · filter_upwards [hS,t4_eventually_cut_gate ha hγ 1 (by norm_num),
      eventually_native_c4_strong_bad 1 (by norm_num),
      eventually_effective_proxy_raw_history_rank_tail] with n hS hT hC hH
    let T := physicalCompleteOffers n
    let H := lowerCommonSteps n
    let g := physicalCompleteGraph n
    let P := actualRankLaw T
    let e₀ := actualRankGate T H g (t4ActualGood n nativeC4CutA)
    let e₁ := actualRankGate T H g (degreeGateStrongPrefix n r nativeC4CutA)
    let e₂ := actualRankGate T H g (nativeC4Strong n)
    let E (ξ : ActualRank T) := (!e₀ ξ)||((e₀ ξ && !e₁ ξ)||
      ((!e₂ ξ)||(decide (effectiveProxySignedRankBad n W nativeC4CutA v ξ) ||
        decide ((n:ℝ)^(7/8:ℝ) < nativeRawProxyErrorAmount n (t4ActualPrefixTrace n ξ)))))
    have hM := prob_mono_on P
      (fun ξ=>decide (effectiveProxyActualPrivateRankBad n r W v ξ)) E (by
        intro ξ _ hbad
        have h0 : e₀ ξ=decide (traceGood (t4ActualGood n nativeC4CutA) 0 g (t4ActualPrefixTrace n ξ)) := rfl
        have h1 : e₁ ξ=decide (traceGood (degreeGateStrongPrefix n r nativeC4CutA) 0 g (t4ActualPrefixTrace n ξ)) := rfl
        have h2 : e₂ ξ=decide (traceGood (nativeC4Strong n) 0 g (t4ActualPrefixTrace n ξ)) := rfl
        unfold E
        rw [h0,h1,h2]
        have H := of_decide_eq_true hbad
        change ¬traceGood (t4ActualGood n nativeC4CutA) 0 g (t4ActualPrefixTrace n ξ) ∨
          ¬traceGood (degreeGateStrongPrefix n r nativeC4CutA) 0 g (t4ActualPrefixTrace n ξ) ∨
          ¬traceGood (nativeC4Strong n) 0 g (t4ActualPrefixTrace n ξ) ∨
          effectiveProxySignedRankBad n W nativeC4CutA v ξ ∨
          (n:ℝ)^(7/8:ℝ) < nativeRawProxyErrorAmount n (t4ActualPrefixTrace n ξ) at H
        by_cases h₀ : traceGood (t4ActualGood n nativeC4CutA) 0 g (t4ActualPrefixTrace n ξ)
        · simp [h₀] at H ⊢
          exact H
        · simp [h₀])
    refine hM.trans ?_
    unfold E
    apply (finite_prob_or_bound P _ _).trans
    have HH := (finite_prob_or_bound P
      (fun ξ=>decide (effectiveProxySignedRankBad n W nativeC4CutA v ξ))
      (fun ξ=>decide ((n:ℝ)^(7/8:ℝ) < nativeRawProxyErrorAmount n (t4ActualPrefixTrace n ξ)))).trans
      (add_le_add_right hH _)
    have HC := (finite_prob_or_bound P (fun ξ=>!e₂ ξ) _).trans (add_le_add hC HH)
    have HS := (finite_prob_or_bound P (fun ξ=>e₀ ξ && !e₁ ξ) _).trans (add_le_add hS HC)
    exact (add_le_add hT HS).trans_eq (by unfold f; ring)

#print axioms effective_proxy_actual_private_rank_bad_small
end
end JSP960.TrueFourCycle
