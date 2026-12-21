module

public import TrueFourCycleEffectiveSignedResourceProxyPathActualChordMean
public import TrueFourCycleEffectiveSignedResourceProxyPathShortWheelActualRank
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Filter MeasureTheory JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.Actual
open scoped BigOperators Classical Topology
noncomputable section

/-- One genuine accepted-prefix exceptional event pays all the
retained simple extra-chord words, all horizons, and all admissible
common fields. The scalar envelope depends only on the true prefix
graph. This is not a bound for repeated labels. -/
theorem effective_proxy_actual_chord_rank_tail
    {A a : ℝ} (hA : 0≤A) (ha : 0<a)
    (S : ℕ→Finset ℕ)
    (hSize : ∀ᶠ N : ℕ in atTop,∀ k∈S N,
      ((2*(k+3)+1:ℕ):ℝ)≤A*(Real.log (N:ℝ))^2) :
    ∀ᶠ N : ℕ in atTop,
      prob (actualRankLaw (physicalCompleteOffers N)) (fun r=>
        decide (traceGood (t4ActualGood N a) 0 (physicalCompleteGraph N) (t4ActualPrefixTrace N r) ∧
          (N:ℝ)^(3/4:ℝ)≤∑ k∈S N,effectiveProxyActualChordEnvelope N k (t4ActualPrefixHost N r)))
      ≤(N:ℝ)^(-3/20:ℝ) := by
  filter_upwards [effective_proxy_actual_chord_envelope_mean hA ha,hSize,
    native_terminal_integer_bounds,eventually_ge_atTop (1:ℕ)] with N hMean hS hNum hN
  let f (G : Graph) := ∑ k∈S N,effectiveProxyActualChordEnvelope N k G
  have hf (G : Graph) : 0≤f G := by
    unfold f
    apply sum_nonneg
    intro k _
    unfold effectiveProxyActualChordEnvelope
    have hD : 0<lowerCommonD N := zero_lt_one.trans_le hNum.1
    apply mul_nonneg (by positivity)
    unfold effectiveCountChordedWheels
    apply sum_nonneg
    intro w _
    unfold hostSeedIndicator
    split <;> norm_num
  have hN0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hP : 0<(N:ℝ)^(3/4:ℝ) := Real.rpow_pos_of_pos hN0 _
  have hUp : guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
      (fun g=>(f g)^1) (lowerCommonSteps N) 0 (physicalCompleteGraph N) ≤(N:ℝ)^(3/5:ℝ) := by
    simpa only [pow_one,f] using hMean (S N) hS
  let P (G : Graph) : Prop := (N:ℝ)^(3/4:ℝ)≤f G
  have hEq := t4_prefix_guarded_event_exact N (t4ActualGood N a) P
  change prob (actualRankLaw (physicalCompleteOffers N)) (fun r=>
    decide (traceGood (t4ActualGood N a) 0 (physicalCompleteGraph N) (t4ActualPrefixTrace N r) ∧
      P (t4ActualPrefixHost N r)))≤_
  rw [hEq]
  refine (guardedHostMean_markov_power _ _ _ hf _ _ hP 1 _ _ _ hUp).trans_eq ?_
  rw [pow_one,←Real.rpow_sub hN0]
  congr 1
  norm_num

#print axioms effective_proxy_actual_chord_rank_tail
end
end JSP960.TrueFourCycle
