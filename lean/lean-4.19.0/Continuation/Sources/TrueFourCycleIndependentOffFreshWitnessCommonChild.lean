module

public import TrueFourCycleIndependentOffFreshWitnessLiftedRow
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- Full two-mark witness restricts exactly to its common active
child. This packages the inductive step used repeatedly before the
fork, not the separate row/sibling factors at the parent. -/
theorem off_fresh_common_child_full_witness
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (C : DegreeGateWordOffer→ℝ) (s : ℝ) (t : Offer) (r : Edge)
    (ht : t∈degreeGateFirstOffers T e p) (hr : r∈degreeGateFirstChildren e t)
    (m n : DegreeGateWordOffer) :
    let A := [(t,r)]
    let M := degreeGatePrependCandidate A m
    let N := degreeGatePrependCandidate A n
    let D := C∘degreeGatePrependCandidate A
    (∀ o∈offFreshCompleteConeRoster (degreeGateDirectRoster T (d+1) e p) e M N,
      degreeGateFiniteConeFailure T (d+1) e C (degreeGateIncoming C s o.1) o) →
    ∀ o∈offFreshCompleteConeRoster (degreeGateDirectRoster T d r (some t)) r m n,
      degreeGateFiniteConeFailure T d r D (degreeGateIncoming D (C ([],t)) o.1) o := by
  intro A M N D hW o ho
  let Q := degreeGatePrependCandidate A o
  have hCases : o=m ∨ o=n ∨ o∈degreeGateMixedOff (degreeGateDirectRoster T d r (some t)) r m n := by
    simpa only [offFreshCompleteConeRoster,mem_insert] using ho
  have hQ : Q∈offFreshCompleteConeRoster (degreeGateDirectRoster T (d+1) e p) e M N := by
    rcases hCases with he|he|he
    · simp [offFreshCompleteConeRoster,Q,M,he]
    · simp [offFreshCompleteConeRoster,Q,N,he]
    · obtain ⟨hO,hVis,hm,hn⟩ := mem_filter.mp he
      have hO' : Q∈degreeGateDirectRoster T (d+1) e p :=
        (degree_gate_direct_child_roster T d e p t r ht hr o).mpr hO
      have hV' : DegreeGateSpineVisits e M.1 Q.1 ∨ DegreeGateSpineVisits e N.1 Q.1 := by
        rcases hVis with h|h
        · exact Or.inl (Or.inr (Or.inr ⟨o.1,rfl,h⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨o.1,rfl,h⟩))
      have hM' : ¬DegreeGateClockCone Q M :=
        fun h=>hm ((off_fresh_prefix_reflects_clock_cone A o m).mp h)
      have hN' : ¬DegreeGateClockCone Q N :=
        fun h=>hn ((off_fresh_prefix_reflects_clock_cone A o n).mp h)
      have hOff : Q∈degreeGateMixedOff (degreeGateDirectRoster T (d+1) e p) e M N :=
        mem_filter.mpr ⟨hO',hV',hM',hN'⟩
      simp [offFreshCompleteConeRoster,hOff]
  have hF := hW Q hQ
  have hDepth : d+1-Q.1.length-1=d-o.1.length-1 := by
    simp only [Q,A,degreeGatePrependCandidate,List.singleton_append,Prod.fst,List.length_cons]
    omega
  have hEnd : degreeGateWordEnd e Q.1=degreeGateWordEnd r o.1 :=
    degree_gate_word_end_append e A o.1
  have hTime : degreeGateIncoming C s Q.1=degreeGateIncoming D (C ([],t)) o.1 :=
    off_fresh_incoming_append C s A o.1
  have hClock : C∘degreeGatePrependCandidate Q.1=D∘degreeGatePrependCandidate o.1 :=
    funext (fun z=>(congrArg C (congrFun (off_fresh_prepend_candidate_comp A o.1) z)).symm)
  unfold degreeGateFiniteConeFailure degreeGateGlobalCandidateFailure at hF ⊢
  rw [hDepth,hEnd,hTime,hClock] at hF
  exact hF

#print axioms off_fresh_common_child_full_witness
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
