module

public import TrueFourCycleIndependentOffFreshEnrolledEndpointsAncestry
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- The actual two τ marks are incomparable once the positive
spines contain no τ occurrence. This uses real roster membership
and the literal coordinate, not distinct physical edge labels. -/
theorem off_fresh_atom_clean_marks_incomparable
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (m n : DegreeGateWordOffer) (τ : Offer)
    (hm : m∈degreeGateDirectRoster T d e p) (hn : n∈degreeGateDirectRoster T d e p)
    (hNe : m≠n) (hM : m.2=τ) (hN : n.2=τ)
    (hNo : ∀ q∈degreeGatePositiveSelected (degreeGateDirectRoster T d e p) m n,q.2≠τ) :
    ¬DegreeGateClockCone m n ∧ ¬DegreeGateClockCone n m := by
  constructor
  · rintro (h|h)
    · exact hNe h
    · exact hNo m (mem_filter.mpr ⟨hm,Or.inr h⟩) hM
  · rintro (h|h)
    · exact hNe h.symm
    · exact hNo n (mem_filter.mpr ⟨hn,Or.inl h⟩) hN

#print axioms off_fresh_atom_clean_marks_incomparable
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
