module

public import TrueFourCycleIndependentOffNativeSharedUnequalActualTail
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

/-- After the first repeat, a later pinned label can be either in
the paid prefix or among newly filled chronological slots. Do not
restrict it to the old paid-prefix vertex set. The finite cap is
enforced on the literal word, and does not reweight the actual stop. -/
def offNativeDynamicRepeatNext (T : Finset Offer) (P : List ℕ→Edge) (V : Finset ℕ)
    (J : ℕ) (S : List ℕ) (q : DegreeGateCompletionSlot) : Finset ℕ :=
  if S.length≤J then
    let C := degreeGateHostBirthOptions T (P S).1 (P S).2
    match q with
    | .fresh => C
    | .repeated => C∩(V∪S.toFinset)
    | .fixed => ∅
  else ∅

theorem off_native_dynamic_repeat_next_budget
    (T : Finset Offer) (P : List ℕ→Edge) (V : Finset ℕ) (J h v : ℕ)
    (hV : V.card≤v) (hRow : ∀ x y,(T.filter fun t=>canonicalEdge x y∈t.edges).card≤h) :
    ∀ S q,(offNativeDynamicRepeatNext T P V J S q).card≤
      degreeGateSlotBudget h (v+J) q := by
  intro S q
  unfold offNativeDynamicRepeatNext
  split
  · rename_i hS
    cases q
    · simpa [degreeGateSlotBudget,degree_gate_host_birth_options_card] using hRow (P S).1 (P S).2
    · refine (Finset.card_le_card Finset.inter_subset_right).trans ?_
      exact (Finset.card_union_le _ _).trans
        (Nat.add_le_add hV ((List.toFinset_card_le S).trans hS))
    · simp [degreeGateSlotBudget]
  · simp

/-- A second or third true repeat pays only the number of previously
filled literal labels, regardless of where their first occurrence
was relative to the first paid repeat. -/
theorem off_native_dynamic_repeat_completion_card
    (T : Finset Offer) (P : List ℕ→Edge) (V : Finset ℕ) (J h v : ℕ)
    (hV : V.card≤v) (hRow : ∀ x y,(T.filter fun t=>canonicalEdge x y∈t.edges).card≤h)
    (S : List ℕ) (Q : List DegreeGateCompletionSlot) :
    (degreeGateCompletionWords (offNativeDynamicRepeatNext T P V J) Q S).card ≤
      h^(Q.count .fresh)*(v+J)^(Q.count .repeated) :=
  degree_gate_completion_budget _ _ _ (off_native_dynamic_repeat_next_budget T P V J h v hV hRow) Q S

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
