module

public import TrueFourCycleEffectiveSignedResourceProxyPathShortWheelActualRank
public import TrueFourCycleEffectiveSignedResourceProxyTetraActualRankCount
public import BookJointSurvivalNormalizedMax
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset MeasureTheory JSP960.CodegreeMomentAssembly
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped Classical BigOperators Topology
noncomputable section

def effectiveProxyMixedRankWheelRawBad (n s : ℕ) (v : ℝ) (g : Graph) : Prop :=
  ∃ k∈range s,(n:ℝ)^v*(n:ℝ)*(lowerCommonD n)^(k+3)≤effectiveCountOccupiedWheels n k g

def effectiveProxyMixedRankTetraRawBad (n : ℕ) (v : ℝ) (g : Graph) : Prop :=
  (n:ℝ)^v*(n:ℝ)*(lowerCommonD n)^3≤
    ((effectiveProxyTetraOccupiedTuples n (liveProposals (physicalCompleteOffers n) g) g).card:ℝ)

def effectiveProxyMixedRankGateBad (n s : ℕ) (a v : ℝ)
    (r : ActualRank (physicalCompleteOffers n)) : Prop :=
  traceGood (t4ActualGood n a) 0 (physicalCompleteGraph n) (t4ActualPrefixTrace n r) ∧
    (effectiveProxyMixedRankWheelRawBad n s v (t4ActualPrefixHost n r) ∨
      effectiveProxyMixedRankTetraRawBad n v (t4ActualPrefixHost n r))

/-- The only extra guards for mixed paths are actual stopped motif
counts, not an externally imposed independent host model. This
probability is taken on the same actual accepted-rank history. -/
theorem effective_proxy_mixed_rank_gate_bad_small
    (s : ℕ) {a v : ℝ} (ha : 0<a) (hv : 0<v) :
    Tendsto (fun n : ℕ=>prob (actualRankLaw (physicalCompleteOffers n))
      (fun r=>decide (effectiveProxyMixedRankGateBad n s a v r))) atTop (𝓝 0) := by
  classical
  have hW := effective_proxy_short_wheel_actual_rank_tail (range s) ha hv
  have hT := effective_proxy_tetra_actual_rank_count_small ha hv
  have hM := hW.add hT
  rw [add_zero] at hM
  apply squeeze_zero' _ _ hM
  · exact Eventually.of_forall fun n=>by
      unfold prob
      exact sum_nonneg fun r hr=>mul_nonneg ((actualRankLaw _).weight_nonneg r hr)
        (by unfold bit;split <;> norm_num)
  · exact Eventually.of_forall fun n=>by
      simp only [effectiveProxyMixedRankGateBad,and_or_left,Bool.decide_or,
        effectiveProxyMixedRankWheelRawBad,effectiveProxyMixedRankTetraRawBad]
      exact finite_prob_or_bound _ _ _

theorem effective_proxy_mixed_rank_gate_extract
    {n s : ℕ} {r : ActualRank (physicalCompleteOffers n)} {a v : ℝ}
    (h : traceGood (t4ActualGood n a) 0 (physicalCompleteGraph n) (t4ActualPrefixTrace n r))
    (hSafe : ¬effectiveProxyMixedRankGateBad n s a v r) :
    let g := t4ActualPrefixHost n r
    let D := lowerCommonD n
    (∀ k<s,effectiveCountOccupiedWheels n k g≤(n:ℝ)^v*(n:ℝ)*D^(k+3)) ∧
    ((effectiveProxyTetraOccupiedTuples n (liveProposals (physicalCompleteOffers n) g) g).card:ℝ)
      ≤(n:ℝ)^v*(n:ℝ)*D^3 := by
  intro g D
  constructor
  · intro k hk
    apply (lt_of_not_ge ?_).le
    intro H
    exact hSafe ⟨h,Or.inl ⟨k,mem_range.mpr hk,H⟩⟩
  · apply (lt_of_not_ge ?_).le
    intro H
    exact hSafe ⟨h,Or.inr H⟩

#print axioms effective_proxy_mixed_rank_gate_bad_small
#print axioms effective_proxy_mixed_rank_gate_extract
end
end JSP960.TrueFourCycle
