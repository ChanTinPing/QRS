module

public import TrueFourCycleIndependentOffFreshNativeRegularRowsApply
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical ENNReal BigOperators
noncomputable section

/-- Atomic availability is a literal exponent on the off roster.
It is one exactly when there are no extra eligible copies of the
differentiated physical type, and itself remains correct at a=1. -/
theorem off_fresh_atom_availability_exact
    (O : Finset DegreeGateWordOffer) (τ : Offer) (a : ℝ≥0∞) :
    (∏ o∈O,(if o.2=τ then 1-a else 1)) =
      (1-a)^((O.filter fun o=>o.2=τ).card) := by
  rw [←Finset.prod_filter,Finset.prod_const]

/-- Sufficient exact certificate for the disappearance of the atom
factor: every occurrence of the switched type in a visited row is
one of the two named/ancestral factors already removed from that row.
This is an incidence condition on actual formal occurrences. -/
theorem off_fresh_actual_off_no_extra_atom
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (m n : DegreeGateWordOffer) (τ : Offer) (a : ℝ≥0∞)
    (hType : ∀ o∈degreeGateDirectRoster T d e p,
      DegreeGateSpineVisits e m.1 o.1 ∨ DegreeGateSpineVisits e n.1 o.1 →
      o.2=τ→DegreeGateClockCone o m ∨ DegreeGateClockCone o n) :
    (∏ o∈degreeGateMixedOff (degreeGateDirectRoster T d e p) e m n,
      (if o.2=τ then 1-a else 1))=1 := by
  apply Finset.prod_eq_one
  intro o ho
  obtain ⟨hR,hVisit,hM,hN⟩ := mem_filter.mp ho
  rw [ite_eq_right (fun he=>(hType o hR hVisit he).elim hM hN)]

/-- Any formal selected occurrence with a different type has a raw
ordinary clock, regardless of the zero-atom dial. -/
theorem off_fresh_selected_positive_raw
    (U : Finset DegreeGateWordOffer) (m n : DegreeGateWordOffer)
    (τ : Offer) (a : ℝ≥0∞)
    (hType : ∀ o∈degreeGatePositiveSelected U m n,o.2≠τ) :
    (fun o : ↥(degreeGatePositiveSelected U m n)=>degreeGateMarkedClock τ a m n o.1) =
      (fun _=>clockMeasure) := by
  funext o
  exact off_fresh_selected_clock_is_raw τ a m n o.1 (Or.inr (Or.inr (hType o.1 o.2)))

#print axioms off_fresh_atom_availability_exact
#print axioms off_fresh_actual_off_no_extra_atom
#print axioms off_fresh_selected_positive_raw
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
