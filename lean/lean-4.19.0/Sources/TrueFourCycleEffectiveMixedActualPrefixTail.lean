module

public import TrueFourCycleEffectiveMixedShortNativeGate
public import BookPrivateCavitySameMStaticTrueDegreeGateHostStrongTail
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Filter JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.GlobalRankLaw JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival.PrefixExpectation JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookPrivateCavity.SameM JSP960.TerminalDegreeAdaptive
open scoped Classical Topology BigOperators
noncomputable section

/-- Transfers actual prefix budgets to original rank probability. This is a
single draw of the prefix, not a comparison with an independently sampled host. -/
theorem effective_actual_prefix_pay_tail (N : ℕ) (P : ℕ→Graph→Prop)
    (pay : Graph→ℝ) (hpay : ∀ g,0≤pay g) (t : ℝ) (ht : 0<t) :
    let T := physicalCompleteOffers N
    let H := lowerCommonSteps N
    let G := physicalCompleteGraph N
    prob (actualRankLaw T) (fun u=>decide (t<pay (t4ActualPrefixHost N u))) ≤
      prob (actualRankLaw T) (fun u=> !(actualRankGate T H G P u)) +
        guardedHostMean T P pay H 0 G / t := by
  intro T H G
  let E := fun u=> !(actualRankGate T H G P u)
  let F := fun u=>decide (traceGood P 0 G (t4ActualPrefixTrace N u) ∧ t<pay (t4ActualPrefixHost N u))
  have hEF : prob (actualRankLaw T) (fun u=>decide (t<pay (t4ActualPrefixHost N u)))≤
      prob (actualRankLaw T) E+prob (actualRankLaw T) F := by
    unfold prob
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro x hx
    rw [←mul_add]
    apply mul_le_mul_of_nonneg_left _ ((actualRankLaw T).weight_nonneg x hx)
    have hEq : actualRankGate T H G P x=decide (traceGood P 0 G (t4ActualPrefixTrace N x)) := rfl
    by_cases h₂ : traceGood P 0 G (t4ActualPrefixTrace N x) <;>
      by_cases h₃ : t<pay (t4ActualPrefixHost N x) <;> simp [E,F,hEq,bit,h₂,h₃]
  refine hEF.trans (add_le_add_right ?_ _)
  change prob (actualRankLaw T) (fun x=>decide (traceGood P 0 G (t4ActualPrefixTrace N x) ∧
    t<pay (t4ActualPrefixHost N x))) ≤ _
  rw [t4_prefix_guarded_event_exact N P (fun g=>t<pay g)]
  rw [t4_guarded_mean_eq_prefix_value,t4_guarded_mean_eq_prefix_value,
    prefixValue_eq_mixed_expectation,prefixValue_eq_mixed_expectation]
  let f := fun w : PrefixTrace H=>if traceGood P 0 G w then pay (host G w) else 0
  have hm := terminal_late_outcome_markov (prefixLaw T H G) f t ht (fun w _=>by
    unfold f
    split
    · exact hpay _
    · exact le_rfl)
  have hrew : mean (prefixLaw T H G)
      (fun w=>if traceGood P 0 G w then (if t<pay (host G w) then 1 else 0) else 0)=
      prob (prefixLaw T H G) (fun w=>decide (t<f w)) := by
    unfold mean prob
    apply sum_congr rfl
    intro w _
    by_cases h₁ : traceGood P 0 G w <;> by_cases h₂ : t<pay (host G w) <;>
      simp [f,bit,h₁,h₂,not_lt_of_ge ht.le]
  rw [hrew]
  exact hm

#print axioms effective_actual_prefix_pay_tail
end
end JSP960.TrueFourCycle

