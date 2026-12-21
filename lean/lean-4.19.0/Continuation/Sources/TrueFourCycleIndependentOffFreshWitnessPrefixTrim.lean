module

public import TrueFourCycleIndependentOffFreshWitnessSiblingSurvives
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- Global incoming time is exactly the local time after trimming
the already traversed prefix, rather than an independently drawn
copy of that prefix's last clock. -/
theorem off_fresh_incoming_append (C : DegreeGateWordOffer→ℝ) (s : ℝ)
    (A B : DegreeGateWord) :
    degreeGateIncoming C s (A++B) =
      degreeGateIncoming (C∘degreeGatePrependCandidate A) (degreeGateIncoming C s A) B := by
  exact degree_gate_incoming_append C s A B

/-- Actual prefix lift reflects the cone order. In particular no
type-level collision can identify two formal terminal switches. -/
theorem off_fresh_prefix_reflects_clock_cone (A : DegreeGateWord)
    (m n : DegreeGateWordOffer) :
    DegreeGateClockCone (degreeGatePrependCandidate A m) (degreeGatePrependCandidate A n) ↔
      DegreeGateClockCone m n := by
  constructor
  · rintro (he|⟨r,Z,hz⟩)
    · have hS := congrArg Prod.snd he
      exact Or.inl (Prod.ext (List.append_cancel_left (congrArg Prod.fst he)) hS)
    · right
      refine ⟨r,Z,?_⟩
      change (((A++m.1)++[(m.2,r)])++Z)=A++n.1 at hz
      apply List.append_cancel_left (as:=A)
      simpa only [List.append_assoc] using hz
  · exact degree_gate_prepend_clock_cone A m n

#print axioms off_fresh_incoming_append
#print axioms off_fresh_prefix_reflects_clock_cone
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
