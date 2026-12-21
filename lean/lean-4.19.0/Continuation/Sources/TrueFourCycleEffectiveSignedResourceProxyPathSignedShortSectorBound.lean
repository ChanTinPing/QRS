module

public import TrueFourCycleEffectiveSignedResourceProxyPathFixedShortEqualWord
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset MeasureTheory Set
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators
noncomputable section

/-- The short-head bill is valid for any selected sum of individual
main signed sectors, not merely for the entire covariance. The
two-clock spoke difference is paid by its positive joint probe. -/
theorem effective_proxy_short_signed_selected_sector_bill {L : ℕ}
    (μ : Fin L→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ j,IsProbabilityMeasure (ν j)]
    (t s : ℝ) (a : Finset (Fin (L+1))) (b : Finset (Fin L)) :
    |((-1:ℝ)^L*(∑ k∈a,∫ x,
        effectiveVertexMeetingMarkKernel (Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)) ν t s x ∂Measure.pi μ))+
      ((-1:ℝ)^(L+1)*(∑ j∈b,effectiveProxyProbeProbability μ ν (j.val+1) (j.rev.val+1) t s))|≤
      effectiveProxyPositiveMainBill μ ν t s := by
  have hSpoke (k : Fin (L+1)) :
      |∫ x,effectiveVertexMeetingMarkKernel (Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)) ν t s x ∂Measure.pi μ|≤
        effectiveProxyProbeProbability μ ν k.val (L-k.val) t s := by
    have h := effective_proxy_spoke_core_abs_le_joint (Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt))
      μ ν t s
    exact h
  have hFace (j : Fin L) : 0≤effectiveProxyProbeProbability μ ν (j.val+1) (j.rev.val+1) t s := by
    unfold effectiveProxyProbeProbability
    positivity
  have hAll (k : Fin (L+1)) :
      0≤effectiveProxyProbeProbability μ ν k.val (L-k.val) t s := by
    unfold effectiveProxyProbeProbability
    positivity
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  unfold effectiveProxyPositiveMainBill
  apply add_le_add
  · exact (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum fun k _=>hSpoke k).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _=>hAll k))
  · rw [abs_of_nonneg (sum_nonneg fun j _=>hFace j)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _=>hFace j

#print axioms effective_proxy_short_signed_selected_sector_bill
end
end JSP960.TrueFourCycle
