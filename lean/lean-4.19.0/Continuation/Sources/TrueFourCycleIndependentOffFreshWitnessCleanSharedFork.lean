module

public import TrueFourCycleIndependentOffFreshWitnessCleanSingleArm
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 600000 in
/-- Actual fork to distinct children of the same live candidate.
The common witness implies both independent-of-the-other-arm
deterministic single differences, with one extra fork minus. -/
theorem off_fresh_clean_shared_fork_value
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (C : DegreeGateWordOffer→ℝ) (s : ℝ) (t : Offer) (l r : Edge)
    (ht : t∈degreeGateFirstOffers T e p)
    (hPair : degreeGateFirstChildren e t={l,r}) (hNe : l≠r)
    (m n : DegreeGateWordOffer)
    (hm : m∈degreeGateDirectRoster T d l (some t))
    (hn : n∈degreeGateDirectRoster T d r (some t))
    (hC : 0<C ([],t) ∧ C ([],t)≤s)
    (hLM : DegreeGatePositiveSpine (C∘degreeGatePrependCandidate [(t,l)]) (C ([],t)) m.1)
    (hRN : DegreeGatePositiveSpine (C∘degreeGatePrependCandidate [(t,r)]) (C ([],t)) n.1) :
    let M := degreeGatePrependCandidate [(t,l)] m
    let N := degreeGatePrependCandidate [(t,r)] n
    (∀ o∈offFreshCompleteConeRoster (degreeGateDirectRoster T (d+1) e p) e M N,
      degreeGateFiniteConeFailure T (d+1) e C (degreeGateIncoming C s o.1) o) →
    offFreshNativeMixedBit T (d+1) e p C s M N =
      (-1:ℝ)^(m.1.length+n.1.length+3) := by
  intro M N hW
  have hl : l∈degreeGateFirstChildren e t := by rw [hPair]; simp
  have hr : r∈degreeGateFirstChildren e t := by rw [hPair]; simp
  have hLR : ¬List.IsPrefix [(t,l)] N.1 :=
    fun he=>degree_gate_two_distinct_suffixes t l r hNe N.1 ⟨he,List.prefix_append _ _⟩
  have hRL : ¬List.IsPrefix [(t,r)] M.1 :=
    fun he=>degree_gate_two_distinct_suffixes t l r hNe M.1 ⟨List.prefix_append _ _,he⟩
  have hWL := off_fresh_single_child_full_witness T d e p C s t l ht hl m N hLR hW
  have hWR0 : ∀ o∈offFreshCompleteConeRoster (degreeGateDirectRoster T (d+1) e p) e N M,
      degreeGateFiniteConeFailure T (d+1) e C (degreeGateIncoming C s o.1) o := by
    intro o ho
    apply hW o
    simp only [offFreshCompleteConeRoster, degreeGateMixedOff, mem_insert, mem_filter] at ho ⊢
    rcases ho with h|h|⟨hO,hV,hN,hM⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨hO,hV.symm,hM,hN⟩)
  have hWR := off_fresh_single_child_full_witness T d e p C s t r ht hr n M hRL hWR0
  have hL := off_fresh_clean_single_arm_value T d l (some t)
    (C∘degreeGatePrependCandidate [(t,l)]) (C ([],t)) m hm hLM hWL
  have hR := off_fresh_clean_single_arm_value T d r (some t)
    (C∘degreeGatePrependCandidate [(t,r)]) (C ([],t)) n hn hRN hWR
  have hA : (∏ q∈(degreeGateFirstOffers T e p).erase t,
      degreeGateTruth (degreeGateCandidateFailure T d e C s q))=1 := by
    apply Finset.prod_eq_one
    intro q hq
    obtain ⟨hne,hq⟩ := mem_erase.mp hq
    have hN (v : Edge) (x : DegreeGateWordOffer) :
        ¬DegreeGateClockCone ([],q) (degreeGatePrependCandidate [(t,v)] x) := by
      rintro (he|⟨u,Z,hZ⟩)
      · have h := congrArg Prod.fst he
        simp [degreeGatePrependCandidate] at h
      · change (q,u)::Z=(t,v)::x.1 at hZ
        exact hne (congrArg Prod.fst (List.cons.inj hZ).1)
    have hF := off_fresh_full_witness_visited_factor T (d+1) e p C s M N []
      (by trivial) (by simp) (Or.inl (Or.inl rfl)) hW q hq (hN l m) (hN r n)
    have hF' : degreeGateCandidateFailure T d e C s q := by
      simpa [degreeGateIncoming,degreeGateWordEnd,degreeGatePrependCandidate,Function.comp_def] using hF
    simp [degreeGateTruth,hF']
  rw [off_fresh_native_trimmed_split T d e p C s t l r ht hPair hNe m n hC.1 hC.2,hA,hL,hR]
  simp only [pow_add,pow_one]
  norm_num

#print axioms off_fresh_clean_shared_fork_value
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
