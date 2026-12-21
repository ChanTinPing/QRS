module

public import TrueFourCycleIndependentOffFreshWitnessNamedNecessity
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- The nonzero true four-world bit forces the full witness event
whose exact probability is computed by actual_named_timed_payment.
In particular the two raw terminal failures are necessary, not a
replacement for their unmarked descendants or an extra approximation. -/
theorem off_fresh_nonzero_implies_full_witness
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (C : DegreeGateWordOffer→ℝ) (s : ℝ) (m n : DegreeGateWordOffer)
    (hm : m∈degreeGateDirectRoster T d e p) (hn : n∈degreeGateDirectRoster T d e p)
    (hmn : ¬DegreeGateClockCone m n) (hnm : ¬DegreeGateClockCone n m)
    (h : offFreshNativeMixedBit T d e p C s m n≠0) :
    DegreeGatePositiveSpine C s m.1 ∧ DegreeGatePositiveSpine C s n.1 ∧
      ∀ o∈offFreshCompleteConeRoster (degreeGateDirectRoster T d e p) e m n,
        degreeGateFiniteConeFailure T d e C (degreeGateIncoming C s o.1) o := by
  unfold offFreshNativeMixedBit at h
  obtain ⟨⟨a,ha,_⟩,⟨b,hb,_⟩⟩ := degree_gate_two_mark_spines T d e p C s m n hm hn h
  refine ⟨degree_gate_positive_spine_real T d e C _ s m
      (fun z=>degree_gate_one_toggle_zero_or C n z b) hb,
    degree_gate_positive_spine_real T d e C _ s n
      (fun z=>degree_gate_one_toggle_zero_or C m z a) ha,?_⟩
  intro o ho
  have hCases : o=m ∨ o=n ∨ o∈degreeGateMixedOff (degreeGateDirectRoster T d e p) e m n := by
    simpa only [offFreshCompleteConeRoster,mem_insert] using ho
  rcases hCases with rfl|rfl|ho'
  · exact off_fresh_one_spine_terminal_raw_of_incomparable T d e p C s _ _ hm hmn hnm b hb
  · exact off_fresh_one_spine_terminal_raw_of_incomparable T d e p C s _ _ hn hnm hmn a ha
  · obtain ⟨hO,hVisit,hAVm,hAVn⟩ := mem_filter.mp ho'
    exact degree_gate_mixed_actual_off_witness T d e p C s m n o hm hn hO h hVisit hAVm hAVn

#print axioms off_fresh_nonzero_implies_full_witness
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
