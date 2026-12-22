module

public import BookPrivateCavitySameMStaticPositiveRootTemplateActual
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Finset Filter JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.JointRankLaw JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.PrefixExpectation JSP960.BookSingleSurvival.RankPermutation
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
open scoped BigOperators Topology Classical
noncomputable section

theorem t4_guarded_mean_eq_prefix_value (T : Finset Offer) (good : ℕ→Graph→Prop)
    (pay : Graph→ℝ) (steps i : ℕ) (g : Graph) :
    guardedHostMean T good pay steps i g=prefixValue T good pay steps i g := by
  induction steps generalizing i g with
  | zero => simp [guardedHostMean,prefixValue,AnnealFixed.guardedQueryMass]
  | succ s ih =>
    simp [guardedHostMean,prefixValue,AnnealFixed.guardedQueryMass,ih]

def t4ActualPrefixTrace (n : ℕ) (r : ActualRank (physicalCompleteOffers n)) :
    PrefixTrace (lowerCommonSteps n) :=
  acceptedTrace (lowerCommonSteps n)
    (scan (physicalCompleteGraph n) (rankList r)).2

def t4ActualPrefixHost (n : ℕ) (r : ActualRank (physicalCompleteOffers n)) : Graph :=
  host (physicalCompleteGraph n) (t4ActualPrefixTrace n r)

theorem t4_prefix_guarded_event_exact (n : ℕ) (good : ℕ→Graph→Prop) (P : Graph→Prop) :
    prob (actualRankLaw (physicalCompleteOffers n)) (fun r =>
      decide (traceGood good 0 (physicalCompleteGraph n) (t4ActualPrefixTrace n r)
        ∧ P (t4ActualPrefixHost n r))) =
    guardedHostMean (physicalCompleteOffers n) good (fun G=>if P G then 1 else 0)
      (lowerCommonSteps n) 0 (physicalCompleteGraph n) := by
  classical
  let T := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let H := lowerCommonSteps n
  let f (w : PrefixTrace H) : Bool := decide (traceGood good 0 g w ∧ P (host g w))
  change prob (actualRankLaw T) (fun r=>f (acceptedTrace H (scan g (rankList r)).2))=_
  rw [rank_accepted_prefix_probability T H g (completeInitial_nodup n) f,
    t4_guarded_mean_eq_prefix_value,prefixValue_eq_mixed_expectation]
  unfold prob mean
  apply sum_congr rfl
  intro w _
  by_cases hG : traceGood good 0 (physicalCompleteGraph n) w <;>
    by_cases hP : P (host (physicalCompleteGraph n) w) <;> simp [f,bit,T,H,g,hG,hP]

theorem t4_prob_finite_exists {I X : Type*} [Fintype I]
    (D : OutcomeLaw X) (p : I→X→Prop) :
    prob D (fun x=>decide (∃ i,p i x))≤∑ i,prob D (fun x=>decide (p i x)) := by
  classical
  unfold prob
  rw [sum_comm]
  simp only [←mul_sum]
  apply sum_le_sum
  intro x hx
  apply mul_le_mul_of_nonneg_left _ (D.weight_nonneg x hx)
  by_cases he : ∃ i,p i x
  · obtain ⟨i,hi⟩ := he
    have he' : ∃ j,p j x := ⟨i,hi⟩
    have hj : bit (decide (p i x))≤∑ j,bit (decide (p j x)) :=
      single_le_sum (f := fun j => bit (decide (p j x))) (fun j _=>by exact (show 0 ≤ bit (decide (p j x)) from by by_cases hj : p j x <;> simp [bit,hj])) (mem_univ i)
    have h1 : bit (decide (∃ i,p i x))=bit (decide (p i x)) := by simp [bit,he',hi]
    rw [h1]
    exact hj
  · simp only [bit,decide_eq_false he,Bool.false_eq_true,ite_false]
    exact sum_nonneg (fun j _=>by by_cases hj : p j x <;> simp [hj])


end
end JSP960.BookPrivateCavity.SameM
