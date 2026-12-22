module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedActualChordGate
public import TrueFourCycleEffectiveSignedResourceProxyPathMixedRankGate
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset MeasureTheory JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.PrefixMixture
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM
open scoped Classical BigOperators Topology
noncomputable section

def effectiveProxySignedRankChordBad (n : ℕ) (a : ℝ)
    (r : ActualRank (physicalCompleteOffers n)) : Prop :=
  traceGood (t4ActualGood n a) 0 (physicalCompleteGraph n) (t4ActualPrefixTrace n r) ∧
    (n:ℝ)^(3/4:ℝ)≤∑ k∈effectiveProxySignedActualChordIndices n,
      effectiveProxyActualChordEnvelope n k (t4ActualPrefixHost n r)

def effectiveProxySignedRankBad (n s : ℕ) (a v : ℝ)
    (r : ActualRank (physicalCompleteOffers n)) : Prop :=
  effectiveProxyMixedRankGateBad n s a v r ∨ effectiveProxySignedRankChordBad n a r

/-- Enlarging the fixed short-wheel window incurs one true rank union,
not a union over physical time. Chorded simple words use the same rank. -/
theorem effective_proxy_signed_rank_bad_small (s : ℕ) {a v : ℝ} (ha : 0<a) (hv : 0<v) :
    Tendsto (fun n : ℕ=>prob (actualRankLaw (physicalCompleteOffers n))
      (fun r=>decide (effectiveProxySignedRankBad n s a v r))) atTop (𝓝 0) := by
  classical
  have hT : Tendsto (fun n : ℕ=>(n:ℝ)^(-3/20:ℝ)) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (by norm_num : 0<(3/20:ℝ))).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ)))
    simpa only [neg_div, Function.comp_def] using h
  have hC : Tendsto (fun n : ℕ=>prob (actualRankLaw (physicalCompleteOffers n))
      (fun r=>decide (effectiveProxySignedRankChordBad n a r))) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hT
    · exact Eventually.of_forall fun n=>by
        unfold prob
        exact sum_nonneg fun r hr=>mul_nonneg ((actualRankLaw _).weight_nonneg r hr)
          (by unfold bit; split <;> norm_num)
    · filter_upwards [effective_proxy_signed_actual_chord_gate ha] with n hBound
      refine le_trans (prob_mono_on _ _ _ ?_) hBound
      intro r _ hr
      exact decide_eq_true (of_decide_eq_true hr : effectiveProxySignedRankChordBad n a r)
  have hS := (effective_proxy_mixed_rank_gate_bad_small s ha hv).add hC
  rw [add_zero] at hS
  apply squeeze_zero' _ _ hS
  · exact Eventually.of_forall fun n=>by
      unfold prob
      exact sum_nonneg fun r hr=>mul_nonneg ((actualRankLaw _).weight_nonneg r hr)
        (by unfold bit; split <;> norm_num)
  · exact Eventually.of_forall fun n=>by
      refine le_trans (prob_mono_on _ _ _ ?_) (finite_prob_or_bound (actualRankLaw (physicalCompleteOffers n))
        (fun r=>decide (effectiveProxyMixedRankGateBad n s a v r))
        (fun r=>decide (effectiveProxySignedRankChordBad n a r)))
      intro r _ hr
      rcases (of_decide_eq_true hr : effectiveProxySignedRankBad n s a v r) with h|h
      · simp only [decide_eq_true h,Bool.true_or]
      · simp only [decide_eq_true h,Bool.or_true]

theorem effective_proxy_signed_rank_extract
    {n s : ℕ} {a v : ℝ} {r : ActualRank (physicalCompleteOffers n)}
    (hGood : traceGood (t4ActualGood n a) 0 (physicalCompleteGraph n) (t4ActualPrefixTrace n r))
    (hSafe : ¬effectiveProxySignedRankBad n s a v r) :
    let g := t4ActualPrefixHost n r
    let D := lowerCommonD n
    (∀ k<s,effectiveCountOccupiedWheels n k g≤(n:ℝ)^v*(n:ℝ)*D^(k+3)) ∧
    ((effectiveProxyTetraOccupiedTuples n (liveProposals (physicalCompleteOffers n) g) g).card:ℝ)
      ≤(n:ℝ)^v*(n:ℝ)*D^3 ∧
    (∑ k∈effectiveProxySignedActualChordIndices n,effectiveProxyActualChordEnvelope n k g) < (n:ℝ)^(3/4:ℝ) := by
  intro g D
  obtain ⟨hW,hT⟩:=effective_proxy_mixed_rank_gate_extract hGood
    (fun h=>hSafe (Or.inl h))
  exact ⟨hW,hT,lt_of_not_ge (fun h=>hSafe (Or.inr ⟨hGood,h⟩))⟩

#print axioms effective_proxy_signed_rank_bad_small
#print axioms effective_proxy_signed_rank_extract
end
end JSP960.TrueFourCycle
