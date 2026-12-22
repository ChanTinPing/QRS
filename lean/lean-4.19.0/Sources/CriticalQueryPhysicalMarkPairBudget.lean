module

public import CriticalQueryOrderedRankPhysicalHits
public import CriticalQueryRawMarkPairs
@[expose] public section

/-! Real old-active marks: one newborn carrying two marks pays the
literal intersection, and two newborns pay the two-draw denominator. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

def physicalExactEndpointMarks (G : SimpleGraph V) [DecidableRel G.Adj]
    (old : J→V) (m : ℕ) (w : Path (Option V) m) : Finset (Fin m×J) := by
  classical
  exact univ.filter (fun e=>orderedRankHits m e.1 (neighbors G (old e.2)) w)

def physicalTwoMarkBudget (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (m : ℕ) (old : J→V) (ef : (Fin m×J)×(Fin m×J)) : ℝ :=
  let D := neighbors G (old ef.1.2)
  let E := neighbors G (old ef.2.2)
  if ef.1.1=ef.2.1 then ((B∩(D∩E)).card:ℝ)/B.card
  else ((B∩D).card:ℝ)*((B∩E).card:ℝ)/((B.card*(B.card-1):ℕ):ℝ)

theorem physical_exact_endpoint_multi_weight
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (m : ℕ)
    (h : m≤B.card) [Fintype (Fin m↪↥B)] [Fintype (OrderedDistinct ↥B)]
    (old : J→V) :
    markMultiWeight (mapLaw (trueUniformOrderedDraw m B h) (physicalExactEndpointMarks G old m))≤
      ∑ ef ∈ (univ : Finset (Fin m×J)).offDiag,physicalTwoMarkBudget G B m old ef := by
  classical
  apply (mark_multi_debt_ordered_pairs _ _).trans
  apply sum_le_sum
  intro ef _
  have he : (fun w=>ef.1∈physicalExactEndpointMarks G old m w ∧ ef.2∈physicalExactEndpointMarks G old m w)=
    (fun w=>orderedRankHits m ef.1.1 (neighbors G (old ef.1.2)) w ∧
      orderedRankHits m ef.2.1 (neighbors G (old ef.2.2)) w) := by
    funext w
    exact propext (by simp only [physicalExactEndpointMarks,mem_filter,mem_univ,true_and])
  rw [he]
  unfold physicalTwoMarkBudget
  by_cases hEq : ef.1.1=ef.2.1
  · rw [ite_eq_left hEq,hEq,physical_same_rank_two_hits_exact]
  · rw [ite_eq_right hEq]
    exact physical_distinct_rank_two_hits_upper _ _ _ _ h _ _ hEq

#print axioms physical_exact_endpoint_multi_weight
end
end JSP960.CriticalQuery.FixedSample

