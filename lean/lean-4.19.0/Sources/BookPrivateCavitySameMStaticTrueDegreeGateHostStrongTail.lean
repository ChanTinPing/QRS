module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostStrongPrefixGuard
public import BookPrivateCavitySameMStaticPositiveRootTemplateTransfer
public import TerminalDegreeLateEnergyPrefixTail
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.GlobalRankLaw JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival.PrefixExpectation JSP960.BookSingleSurvival.PrefixMixture
open JSP960.TerminalDegreeAdaptive
open scoped Classical Topology BigOperators
noncomputable section

theorem degree_gate_strong_prefix_tail (N r : ℕ) (a : ℝ) (base : Offer) (t : ℝ) (ht : 0<t) :
    let T := physicalCompleteOffers N
    let H := lowerCommonSteps N
    let G := physicalCompleteGraph N
    let P := degreeGateStrongPrefix N r a
    let pay := fun g=>terminalVectorEnergy (lateDegreePredictor N g (lateDegreeRootPay N base g))
    lateDegreeNativePrefixTail a base N t ≤
      prob (actualRankLaw T) (fun u=>actualRankGate T H G (t4ActualGood N a) u &&
        !actualRankGate T H G P u) + guardedHostMean T P pay H 0 G / t := by
  intro T H G P pay
  let good := t4ActualGood N a
  let E := fun u=>actualRankGate T H G good u && !actualRankGate T H G P u
  let F := fun u=>decide (traceGood P 0 G (t4ActualPrefixTrace N u) ∧ t<pay (t4ActualPrefixHost N u))
  have hEF : lateDegreeNativePrefixTail a base N t ≤ prob (actualRankLaw T) E+prob (actualRankLaw T) F := by
    change prob (actualRankLaw T) _ ≤ _
    unfold prob
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro x hx
    rw [←mul_add]
    apply mul_le_mul_of_nonneg_left _ ((actualRankLaw T).weight_nonneg x hx)
    have hEq : ∀ S : ℕ→Graph→Prop,actualRankGate T H G S x=decide (traceGood S 0 G (t4ActualPrefixTrace N x)) := fun _=>rfl
    have hBit : bit (decide (traceGood good 0 G (t4ActualPrefixTrace N x) ∧
        t<pay (t4ActualPrefixHost N x)))≤bit (E x)+bit (F x) := by
      by_cases h1 : traceGood good 0 G (t4ActualPrefixTrace N x) <;>
      by_cases h2 : traceGood P 0 G (t4ActualPrefixTrace N x) <;>
      by_cases h3 : t<pay (t4ActualPrefixHost N x) <;> simp [E,F,hEq,bit,h1,h2,h3]
    exact hBit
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
    · unfold pay terminalVectorEnergy
      exact sum_nonneg fun _ _=>sq_nonneg _
    · exact le_rfl)
  have hrew : mean (prefixLaw T H G)
      (fun w=>if traceGood P 0 G w then (if t<pay (host G w) then 1 else 0) else 0)=
      prob (prefixLaw T H G) (fun w=>decide (t<f w)) := by
    unfold mean prob
    apply sum_congr rfl
    intro w _
    by_cases h1 : traceGood P 0 G w <;> by_cases h2 : t<pay (host G w) <;>
      simp [f,bit,h1,h2,not_lt_of_ge ht.le]
  rw [hrew]
  exact hm

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
