module

public import BookPrivateCavitySameMStaticObservedActualLaws
public import BookJointSurvivalOriginalDeletionMaximum
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM

open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.CodegreeMomentAssembly JSP960.BookSingleSurvival.HistoryExpectation

/-- For every event on the entire labelled adjacency matrix, the law in
the TV comparison is the law obtained by choosing a uniformly random
live triangle at each step. The two distinguished labels are vertices of
the graph and take part in the same deletion process as every other label. -/
theorem actualPhysicalStaticLaw_eq_uniformDeletion
    (V : Type*) [Fintype V] [DecidableEq V]
    (query : ((V ⊕ Bool) → (V ⊕ Bool) → Bool) → Bool) :
    let n := Fintype.card V + 2
    prob (actualPhysicalStaticLaw V) (fun G => query G.val) =
      greedyMean (physicalCompleteOffers n)
        (fun g => bit (query (finiteTerminalGraphBool (staticCarrierRelabel V) g)))
        (n.choose 2) (physicalCompleteGraph n) := by
  classical
  let n := Fintype.card V + 2
  let test := fun g => query (finiteTerminalGraphBool (staticCarrierRelabel V) g)
  have hLen : (physicalCompleteGraph n).length ≤ n.choose 2 := by
    change (physicalCompleteEdges n).toList.length ≤ n.choose 2
    rw [Finset.length_toList, physicalCompleteEdges_card]
  have h := actual_rank_terminal_query_eq_uniform_deletion (physicalCompleteOffers n)
    (physicalCompleteGraph n) (completeInitial_nodup n) test (n.choose 2) hLen
  refine Eq.trans ?_ h
  rw [actualPhysicalStaticLaw_prob]
  unfold actualPhysicalStaticMass actualStaticRankPush
  rw [weightedTest_pushforward_finite, prob_eq_fullWeight]
  unfold weightedTest
  apply Finset.sum_congr rfl
  intro r _
  have he : query (physicalStaticRankCarrier V r).val =
      test (actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r) := rfl
  dsimp only
  simp only [he]
  cases test (actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r) <;>
    simp [bit, n]

#print axioms actualPhysicalStaticLaw_eq_uniformDeletion

end JSP960.BookPrivateCavity.SameM
