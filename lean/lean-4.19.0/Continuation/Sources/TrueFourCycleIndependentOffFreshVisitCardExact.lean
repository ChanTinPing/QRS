module

public import TrueFourCycleIndependentOffFreshRegularRowsRelative
public import BookPrivateCavitySameMStaticTrueDegreeGateMarkedForkMass
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- One regular comparison cost per visited call: initial root plus
exactly two actual children per selected positive occurrence. -/
theorem off_fresh_visit_words_card_exact
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (m n : DegreeGateWordOffer) :
    let U := degreeGateDirectRoster T d e p
    (degreeGateVisitWords U e m n).card=
      1+2*(degreeGatePositiveSelected U m n).card := by
  exact degree_gate_visit_card_eq T d e p m n

#print axioms off_fresh_visit_words_card_exact
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
