module

public import TrueFourCycleIndependentOffFreshWitnessIntegralExact
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- Extract the *actual* named ordinary failure at the terminal
candidate from a one-spine certificate, with its correct inherited
horizon and remaining depth. -/
theorem off_fresh_one_spine_terminal_failure
    (T : Finset Offer) (d : ℕ) (e : Edge)
    (C : DegreeGateWordOffer→ℝ) (s : ℝ) (m : DegreeGateWordOffer)
    (h : degreeGateOneSpine T d e C s m) :
    degreeGateFiniteConeFailure T d e C (degreeGateIncoming C s m.1) m := by
  induction d generalizing e C s m with
  | zero => cases h
  | succ d ih =>
    obtain ⟨W,t⟩ := m
    cases W with
    | nil =>
      have h' : degreeGateCandidateFailure T d e C s t := h
      have hComp : C ∘ degreeGatePrependCandidate [] = C := by
        funext z
        cases z
        rfl
      simpa [degreeGateFiniteConeFailure, degreeGateGlobalCandidateFailure,
        degreeGateIncoming, degreeGateWordEnd, hComp] using h'
    | cons x W =>
      obtain ⟨u,v⟩ := x
      change 0<C ([],u) ∧ C ([],u)≤s ∧ _ ∧ _ at h
      let Z := C∘degreeGatePrependCandidate [(u,v)]
      have hL : degreeGateOneSpine T d v Z (C ([],u)) (W,t) := h.2.2.2
      have hF := ih v Z (C ([],u)) (W,t) hL
      have hDepth : d+1-((u,v)::W).length-1=d-W.length-1 := by
        simp only [List.length_cons]
        omega
      have hE : degreeGateWordEnd e ((u,v)::W)=degreeGateWordEnd v W :=
        degree_gate_word_end_append e [(u,v)] W
      unfold degreeGateFiniteConeFailure degreeGateGlobalCandidateFailure at *
      rw [hDepth,hE]
      change degreeGateCandidateFailure T (d-W.length-1) (degreeGateWordEnd v W)
        (C∘degreeGatePrependCandidate ((u,v)::W))
        (degreeGateIncoming Z (C ([],u)) W) t
      have hZ : Z∘degreeGatePrependCandidate W=C∘degreeGatePrependCandidate ((u,v)::W) :=
        funext (fun q=>congrArg C (congrFun (off_fresh_prepend_candidate_comp [(u,v)] W) q))
      rwa [hZ] at hF

/-- An incomparable named switch leaves the terminal cone and its
ancestor clocks unchanged, even if it has the same physical type. -/
theorem off_fresh_one_spine_terminal_raw_of_incomparable
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (C : DegreeGateWordOffer→ℝ) (s : ℝ) (m n : DegreeGateWordOffer)
    (hm : m∈degreeGateDirectRoster T d e p)
    (hmn : ¬DegreeGateClockCone m n) (hnm : ¬DegreeGateClockCone n m)
    (b : Bool) (h : degreeGateOneSpine T d e (degreeGateOneMarkClock C n b) s m) :
    degreeGateFiniteConeFailure T d e C (degreeGateIncoming C s m.1) m := by
  let D := degreeGateOneMarkClock C n b
  have hF := off_fresh_one_spine_terminal_failure T d e D s m h
  have hT : degreeGateIncoming D s m.1=degreeGateIncoming C s m.1 := by
    apply degree_gate_incoming_clocks_eq
    intro u hu
    exact degree_gate_one_mark_clock_inactive C n u b (fun h=>hnm (Or.inr (h ▸ hu)))
  rw [hT] at hF
  exact (degree_gate_finite_cone_failure_congr T d e p D C _ m hm
    (fun u _ hu=>degree_gate_one_mark_clock_inactive C n u b (fun h=>hmn (h ▸ hu)))).mp hF

#print axioms off_fresh_one_spine_terminal_raw_of_incomparable
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
