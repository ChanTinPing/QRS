module

public import TrueFourCycleIndependentOffFreshWitnessFullNecessity
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- Extract any visited call's untouched first-candidate failure
from the shared full witness. It keeps that call's actual omitted
parent, rather than the physical triangle type in a different call. -/
theorem off_fresh_full_witness_visited_factor
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (C : DegreeGateWordOffer→ℝ) (s : ℝ) (m n : DegreeGateWordOffer)
    (H : DegreeGateWord) (hH : degreeGateAllowedWord T e p H) (hD : H.length<d)
    (hVis : DegreeGateSpineVisits e m.1 H ∨ DegreeGateSpineVisits e n.1 H)
    (hW : ∀ o∈offFreshCompleteConeRoster (degreeGateDirectRoster T d e p) e m n,
      degreeGateFiniteConeFailure T d e C (degreeGateIncoming C s o.1) o)
    (u : Offer)
    (hu : u∈degreeGateFirstOffers T (degreeGateWordEnd e H) (degreeGateWordLast p H))
    (hM : ¬DegreeGateClockCone (H,u) m) (hN : ¬DegreeGateClockCone (H,u) n) :
    degreeGateCandidateFailure T (d-H.length-1) (degreeGateWordEnd e H)
      (C∘degreeGatePrependCandidate H) (degreeGateIncoming C s H) u := by
  obtain ⟨hT,hNot,hE⟩ := mem_filter.mp hu
  have hU : (H,u)∈degreeGateDirectRoster T d e p :=
    (degree_gate_direct_roster_spec T d e p H u).mpr ⟨hH,hD,hT,hNot,hE⟩
  have hO : (H,u)∈degreeGateMixedOff (degreeGateDirectRoster T d e p) e m n :=
    mem_filter.mpr ⟨hU,hVis,hM,hN⟩
  have h := hW (H,u) (by simp [offFreshCompleteConeRoster,hO])
  exact h

#print axioms off_fresh_full_witness_visited_factor
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
