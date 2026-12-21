module

public import TrueFourCycleIndependentOffFreshWitnessVisitedFactor
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- Exact inactive sibling-call payoff from the complete witness.
Every genuine root factor in the sibling call is untouched; this
requires its *formal* prefix to differ from both active arms. The
zero-residual-depth case is the empty true suffix. -/
theorem off_fresh_full_witness_sibling_survives
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (C : DegreeGateWordOffer→ℝ) (s : ℝ) (m n : DegreeGateWordOffer)
    (H : DegreeGateWord) (hH : degreeGateAllowedWord T e p H)
    (hVis : DegreeGateSpineVisits e m.1 H ∨ DegreeGateSpineVisits e n.1 H)
    (hAway : ∀ u, ¬DegreeGateClockCone (H,u) m ∧ ¬DegreeGateClockCone (H,u) n)
    (hW : ∀ o∈offFreshCompleteConeRoster (degreeGateDirectRoster T d e p) e m n,
      degreeGateFiniteConeFailure T d e C (degreeGateIncoming C s o.1) o) :
    degreeGateDirectSurvives T (d-H.length) (degreeGateWordEnd e H) (degreeGateWordLast p H)
      (C∘degreeGatePrependCandidate H) (degreeGateIncoming C s H) := by
  cases hDep : d-H.length with
  | zero => simp [degreeGateDirectSurvives]
  | succ j =>
    have hD : H.length<d := by omega
    have hJ : d-H.length-1=j := by omega
    change ∀ u∈degreeGateFirstOffers T (degreeGateWordEnd e H) (degreeGateWordLast p H),
      degreeGateCandidateFailure T j (degreeGateWordEnd e H)
        (C∘degreeGatePrependCandidate H) (degreeGateIncoming C s H) u
    intro u hu
    simpa only [hJ] using off_fresh_full_witness_visited_factor
      T d e p C s m n H hH hD hVis hW u hu (hAway u).1 (hAway u).2

/-- A branch outside both marked formal words is inactive even if
the same physical offer is repeated elsewhere in the native tree. -/
theorem off_fresh_cone_absent_if_not_word_prefix (H : DegreeGateWord)
    (m : DegreeGateWordOffer) (h : ¬List.IsPrefix H m.1) :
    ∀ u, ¬DegreeGateClockCone (H,u) m := by
  intro u hQ
  apply h
  rcases hQ with he|⟨r,V,hV⟩
  · cases he
    exact List.prefix_rfl
  · refine ⟨[(u,r)]++V,?_⟩
    exact (List.append_assoc _ _ _).symm.trans hV

#print axioms off_fresh_full_witness_sibling_survives
#print axioms off_fresh_cone_absent_if_not_word_prefix
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
