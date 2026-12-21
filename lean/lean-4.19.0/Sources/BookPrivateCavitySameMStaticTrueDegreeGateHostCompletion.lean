module

public import BookPrivateCavitySameMStaticTrueDegreeGateRepeatCompletion
public import BookPrivateCavitySameMStaticTrueDegreeGateHostOrientedCode
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

def degreeGateHostBirthOptions (T : Finset Offer) (x y : ℕ) : Finset ℕ :=
  ((T.filter fun t => canonicalEdge x y∈t.edges)).image (degreeGateThird (canonicalEdge x y))

theorem degree_gate_host_birth_options_card (T : Finset Offer) (x y : ℕ) :
    (degreeGateHostBirthOptions T x y).card = (T.filter fun t => canonicalEdge x y∈t.edges).card := by
  unfold degreeGateHostBirthOptions
  apply card_image_of_injOn
  intro t ht s hs h
  exact degree_gate_offer_third_injective _ _ _ (mem_filter.mp ht).2 (mem_filter.mp hs).2 h

def degreeGateHostNext (T : Finset Offer) (P : List ℕ → ℕ×ℕ) (V : Finset ℕ)
    (S : List ℕ) (q : DegreeGateCompletionSlot) : Finset ℕ :=
  match q with
  | .fresh => degreeGateHostBirthOptions T (P S).1 (P S).2
  | .repeated => degreeGateHostBirthOptions T (P S).1 (P S).2 ∩ V
  | .fixed => ∅

theorem degree_gate_host_next_budget (T : Finset Offer) (P : List ℕ → ℕ×ℕ) (V : Finset ℕ)
    (h : ℕ) (hRow : ∀ x y, (T.filter fun t => canonicalEdge x y∈t.edges).card≤h) :
    ∀ S q,(degreeGateHostNext T P V S q).card≤degreeGateSlotBudget h V.card q := by
  intro S q
  cases q
  · simpa [degreeGateHostNext,degreeGateSlotBudget,degree_gate_host_birth_options_card] using hRow (P S).1 (P S).2
  · exact card_le_card inter_subset_right
  · simp [degreeGateHostNext,degreeGateSlotBudget]

theorem degree_gate_host_completion_card (T : Finset Offer) (P : List ℕ→ℕ×ℕ) (V : Finset ℕ)
    (h : ℕ) (hRow : ∀ x y,(T.filter fun t=>canonicalEdge x y∈t.edges).card≤h)
    (S : List ℕ) (Q : List DegreeGateCompletionSlot) :
    (degreeGateCompletionWords (degreeGateHostNext T P V) Q S).card ≤
      h^(Q.count .fresh)*V.card^(Q.count .repeated) :=
  degree_gate_completion_budget _ _ _ (degree_gate_host_next_budget T P V h hRow) Q S

theorem degree_gate_host_completion_pays_marker (T : Finset Offer) (P : List ℕ→ℕ×ℕ) (V : Finset ℕ)
    (h : ℕ) (hRow : ∀ x y,(T.filter fun t=>canonicalEdge x y∈t.edges).card≤h)
    (S : List ℕ) (Q : List DegreeGateCompletionSlot) (hQ : Q.count .repeated=1) :
    (degreeGateCompletionWords (degreeGateHostNext T P V) Q S).card*h ≤
      h^(Q.count .fresh+1)*V.card :=
  degree_gate_one_repeat_slot_saves_paid_type _ _ _ (degree_gate_host_next_budget T P V h hRow) Q S hQ

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
