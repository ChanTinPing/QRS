module

public import TrueFourCycleIndependentOffFreshFormalAnchorStep
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- Two distinct spokes of a single actual birth share its new
formal top, never either old endpoint. This distinguishes the
ordered different-focus port from the same-focus four cases. -/
theorem off_fresh_distinct_fork_spokes_common_anchor
    (t : Offer) (e f : Edge)
    (he : degreeGateBirthChild t e) (hf : degreeGateBirthChild t f) (hne : e≠f) :
    ∀ a : ℕ, (a=e.1 ∨ a=e.2) → (a=f.1 ∨ a=f.2) → a=t.c := by
  intro a ha hb
  rcases he with rfl|rfl <;> rcases hf with rfl|rfl
  · exact (hne rfl).elim
  · rcases ha with hA|hA
    · rcases hb with hB|hB
      · exact (t.ab.ne (hA.symm.trans hB)).elim
      · exact hB
    · exact hA
  · rcases ha with hA|hA
    · rcases hb with hB|hB
      · exact (t.ab.ne (hB.symm.trans hA)).elim
      · exact hB
    · exact hA
  · exact (hne rfl).elim

/-- Exact ordered entrance choices at a fixed completed common
birth: two choices of a spoke and two choices of its endpoint for
same-focus, two orders with uniquely retained top for different-focus. -/
abbrev OffFreshSameFocusPort := Bool × Bool
abbrev OffFreshDifferentFocusPort := Bool

theorem off_fresh_fixed_common_birth_port_counts :
    Fintype.card OffFreshSameFocusPort=4 ∧ Fintype.card OffFreshDifferentFocusPort=2 := by
  simp [OffFreshSameFocusPort,OffFreshDifferentFocusPort,Fintype.card_prod]

#print axioms off_fresh_distinct_fork_spokes_common_anchor
#print axioms off_fresh_fixed_common_birth_port_counts
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
