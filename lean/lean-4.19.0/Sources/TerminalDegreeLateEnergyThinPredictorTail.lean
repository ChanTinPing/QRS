module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostStrongTail
public import TerminalDegreeLateEnergyThinPredictorSchedule
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.GlobalRankLaw JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival.PrefixExpectation JSP960.BookSingleSurvival.PrefixMixture
open JSP960.TerminalDegreeAdaptive
open JSP960.BookSingleSurvival.JointRankLaw JSP960.BookSingleSurvival.RankPermutation
open scoped Classical Topology BigOperators
noncomputable section

def thinActualPrefixTrace (n : ℕ) (r : ActualRank (physicalCompleteOffers n)) :
    PrefixTrace (JSP960.BookSingleSurvival.IntegerCut.actualCut lateDegreeThinEta n) :=
  acceptedTrace (JSP960.BookSingleSurvival.IntegerCut.actualCut lateDegreeThinEta n)
    (scan (physicalCompleteGraph n) (rankList r)).2

def thinActualPrefixHost (n : ℕ) (r : ActualRank (physicalCompleteOffers n)) : Graph :=
  host (physicalCompleteGraph n) (thinActualPrefixTrace n r)

theorem thin_prefix_guarded_event_exact (n : ℕ) (good : ℕ→Graph→Prop) (P : Graph→Prop) :
    prob (actualRankLaw (physicalCompleteOffers n)) (fun r =>
      decide (traceGood good 0 (physicalCompleteGraph n) (thinActualPrefixTrace n r)
        ∧ P (thinActualPrefixHost n r))) =
    guardedHostMean (physicalCompleteOffers n) good (fun G=>if P G then 1 else 0)
      ((JSP960.BookSingleSurvival.IntegerCut.actualCut lateDegreeThinEta n)) 0 (physicalCompleteGraph n) := by
  classical
  let T := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let H := (JSP960.BookSingleSurvival.IntegerCut.actualCut lateDegreeThinEta n)
  let f (w : PrefixTrace H) : Bool := decide (traceGood good 0 g w ∧ P (host g w))
  change prob (actualRankLaw T) (fun r=>f (acceptedTrace H (scan g (rankList r)).2))=_
  rw [rank_accepted_prefix_probability T H g (completeInitial_nodup n) f,
    t4_guarded_mean_eq_prefix_value,prefixValue_eq_mixed_expectation]
  unfold prob mean
  apply sum_congr rfl
  intro w _
  by_cases hG : traceGood good 0 (physicalCompleteGraph n) w <;>
    by_cases hP : P (host (physicalCompleteGraph n) w) <;> simp [f,bit,T,H,g,hG,hP]


theorem degree_gate_thin_strong_prefix_tail (N r : ℕ) (hN : 0<N) (base : Offer) :
    let T := physicalCompleteOffers N
    let H := (JSP960.BookSingleSurvival.IntegerCut.actualCut lateDegreeThinEta N)
    let G := physicalCompleteGraph N
    let P := degreeGateThinStrongPrefix N r
    let pay := fun g=>terminalVectorEnergy (lateDegreePredictor N g (lateDegreeRootPay N base g))
    let t := (N:ℝ)^(3/2+lateDegreeThinDelta)/4
    lateDegreeThinPredTail base N ≤
      prob (actualRankLaw T) (fun u=>actualRankGate T H G (lateDegreePortableGuard lateDegreeThinEta lateDegreeThinA lateDegreeThinJ N) u &&
        !actualRankGate T H G P u) + guardedHostMean T P pay H 0 G / t := by
  intro T H G P pay t
  have ht : 0<t := by dsimp [t]; positivity
  let good := lateDegreePortableGuard lateDegreeThinEta lateDegreeThinA lateDegreeThinJ N
  let E := fun u=>actualRankGate T H G good u && !actualRankGate T H G P u
  let F := fun u=>decide (traceGood P 0 G (thinActualPrefixTrace N u) ∧ t<pay (thinActualPrefixHost N u))
  have hEF : lateDegreeThinPredTail base N ≤ prob (actualRankLaw T) E+prob (actualRankLaw T) F := by
    unfold lateDegreeThinPredTail
    rw [←rank_accepted_prefix_probability T H G (completeInitial_nodup N)]
    unfold prob
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro x hx
    rw [←mul_add]
    apply mul_le_mul_of_nonneg_left _ ((actualRankLaw T).weight_nonneg x hx)
    have hEq : ∀ S : ℕ→Graph→Prop,actualRankGate T H G S x=decide (traceGood S 0 G (thinActualPrefixTrace N x)) := fun _=>rfl
    have hBit : bit (decide (traceGood good 0 G (thinActualPrefixTrace N x) ∧
        t<pay (thinActualPrefixHost N x)))≤bit (E x)+bit (F x) := by
      by_cases h1 : traceGood good 0 G (thinActualPrefixTrace N x) <;>
      by_cases h2 : traceGood P 0 G (thinActualPrefixTrace N x) <;>
      by_cases h3 : t<pay (thinActualPrefixHost N x) <;> simp [E,F,hEq,bit,h1,h2,h3]
    exact hBit
  refine hEF.trans (add_le_add_right ?_ _)
  change prob (actualRankLaw T) (fun x=>decide (traceGood P 0 G (thinActualPrefixTrace N x) ∧
    t<pay (thinActualPrefixHost N x))) ≤ _
  rw [thin_prefix_guarded_event_exact N P (fun g=>t<pay g)]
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

theorem degree_gate_thin_predictor_from_energy_budget (base : Offer) (c ν : ℝ)
    (hc : 0≤c) (hν : ν≤1/100000000000000000)
    (hEnergy : ∀ r : ℕ,∀ᶠ n : ℕ in atTop,
      guardedHostMean (physicalCompleteOffers n) (degreeGateThinStrongPrefix n r)
        (fun g=>terminalVectorEnergy (lateDegreePredictor n g (lateDegreeRootPay n base g)))
        (JSP960.BookSingleSurvival.IntegerCut.actualCut lateDegreeThinEta n) 0
        (physicalCompleteGraph n)≤thinDegreeGridBudget n (c*(n:ℝ)^ν)) :
    Tendsto (lateDegreeThinPredTail base) atTop (𝓝 0) := by
  obtain ⟨r,hr⟩ := degree_gate_thin_strong_prefix_base_loss 1 (by norm_num)
  have hB := (thin_degree_grid_budget_small c ν hc hν).const_mul 4
  have hG := (((tendsto_rpow_neg_atTop (show (0:ℝ)<1 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul 7)
  have h := hG.add hB
  simp only [mul_zero,add_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall (fun n=>by
      unfold lateDegreeThinPredTail prob
      exact sum_nonneg fun w hw=>mul_nonneg ((prefixLaw (physicalCompleteOffers n)
        (JSP960.BookSingleSurvival.IntegerCut.actualCut lateDegreeThinEta n)
        (physicalCompleteGraph n)).weight_nonneg w hw) (by unfold bit; split <;> norm_num))
  · filter_upwards [hr,hEnergy r,eventually_gt_atTop (0:ℕ)] with n hR hEn hn
    have hx : 0<(n:ℝ) := by exact_mod_cast hn
    have ht := div_pos (Real.rpow_pos_of_pos hx (3/2+lateDegreeThinDelta)) (show (0:ℝ)<4 by norm_num)
    refine (degree_gate_thin_strong_prefix_tail n r hn base).trans
      ((add_le_add hR (div_le_div_of_nonneg_right hEn ht.le)).trans_eq ?_)
    dsimp only [Function.comp_def]
    ring

#print axioms degree_gate_thin_strong_prefix_tail
#print axioms degree_gate_thin_predictor_from_energy_budget
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
