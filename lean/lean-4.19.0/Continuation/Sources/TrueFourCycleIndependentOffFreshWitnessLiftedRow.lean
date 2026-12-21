module

public import TrueFourCycleIndependentOffFreshWitnessPrefixTrim
public import TrueFourCycleIndependentOffFreshNativeChartCleanValue
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- A visited child row, including a sibling row at the origin of
the local witness, lifts through the actual active prefix. -/
theorem off_fresh_spine_visit_prefix_lift (A M H : DegreeGateWord) (e : Edge)
    (h : DegreeGateSpineVisits (degreeGateWordEnd e A) M H) :
    DegreeGateSpineVisits e (A++M) (A++H) := by
  induction A generalizing e with
  | nil => exact h
  | cons z A ih =>
    obtain ⟨t,r⟩ := z
    have hE : degreeGateWordEnd e ((t,r)::A)=degreeGateWordEnd r A :=
      degree_gate_word_end_append e [(t,r)] A
    rw [hE] at h
    exact Or.inr (Or.inr ⟨A++H,rfl,ih r h⟩)

/-- When a local row lies on a marked arm, its sibling or off-row
candidate above the actual remaining suffix can be priced directly
using the original canonical witness. The local candidate may appear
in the other arm only if it has the same formal address, handled by
the second explicit cone exclusion. -/
theorem off_fresh_lifted_witness_row_factor
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (C : DegreeGateWordOffer→ℝ) (s : ℝ) (A M H : DegreeGateWord) (t u : Offer)
    (n : DegreeGateWordOffer)
    (hH : degreeGateAllowedWord T e p (A++H)) (hD : (A++H).length<d)
    (hV : DegreeGateSpineVisits (degreeGateWordEnd e A) M H)
    (hu : u∈degreeGateFirstOffers T (degreeGateWordEnd e (A++H)) (degreeGateWordLast p (A++H)))
    (h1 : ¬DegreeGateClockCone (H,u) (M,t))
    (h2 : ¬DegreeGateClockCone (A++H,u) n)
    (hW : ∀ o∈offFreshCompleteConeRoster (degreeGateDirectRoster T d e p) e
      (degreeGatePrependCandidate A (M,t)) n,
      degreeGateFiniteConeFailure T d e C (degreeGateIncoming C s o.1) o) :
    degreeGateCandidateFailure T (d-(A++H).length-1) (degreeGateWordEnd e (A++H))
      ((C∘degreeGatePrependCandidate A)∘degreeGatePrependCandidate H)
      (degreeGateIncoming (C∘degreeGatePrependCandidate A) (degreeGateIncoming C s A) H) u := by
  have hv' : DegreeGateSpineVisits e (degreeGatePrependCandidate A (M,t)).1 (A++H) :=
    off_fresh_spine_visit_prefix_lift A M H e hV
  have h1' : ¬DegreeGateClockCone (A++H,u) (degreeGatePrependCandidate A (M,t)) :=
    fun h=>h1 ((off_fresh_prefix_reflects_clock_cone A (H,u) (M,t)).mp h)
  have h := off_fresh_full_witness_visited_factor T d e p C s _ n (A++H) hH hD
    (Or.inl hv') hW u hu h1' h2
  rw [off_fresh_incoming_append] at h
  have hF : (C∘degreeGatePrependCandidate A)∘degreeGatePrependCandidate H =
      C∘degreeGatePrependCandidate (A++H) :=
    funext (fun q=>congrArg C (congrFun (off_fresh_prepend_candidate_comp A H) q))
  rwa [hF]

#print axioms off_fresh_lifted_witness_row_factor
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
