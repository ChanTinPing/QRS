module

public import TrueFourCycleIndependentOffFreshWitnessCleanCandidateBranch
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem off_fresh_below_excludes_other_root_cone
    (e : Edge) (t u : Offer) (m : DegreeGateWordOffer)
    (hne : t≠u) (h : DegreeGateBelowCandidate e u m) :
    ¬DegreeGateClockCone ([],t) m := by
  rcases h with hM|⟨r,_,⟨W,hW⟩⟩
  · subst m
    rintro (he|⟨v,V,hV⟩)
    · exact hne (congrArg Prod.snd he)
    · simp at hV
  · rintro (he|⟨v,V,hV⟩)
    · have h' := congrArg Prod.fst he
      change []=m.1 at h'
      rw [←h'] at hW
      simp at hW
    · change (t,v)::V=m.1 at hV
      change (u,r)::W=m.1 at hW
      exact hne (congrArg Prod.fst (List.cons.inj (hV.trans hW.symm)).1)

/-- Exact parity at a distinct-first-candidate fork. Both terminal
and genuine-descendant arms are admitted. No shared candidate
minus is inserted, and the actual parent row erases both candidates. -/
theorem off_fresh_clean_distinct_fork_value
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (C : DegreeGateWordOffer→ℝ) (s : ℝ) (t u : Offer)
    (ht : t∈degreeGateFirstOffers T e p) (hu : u∈degreeGateFirstOffers T e p) (hne : t≠u)
    (m n : DegreeGateWordOffer)
    (hm : m∈degreeGateDirectRoster T (d+1) e p) (hn : n∈degreeGateDirectRoster T (d+1) e p)
    (hM : DegreeGateBelowCandidate e t m) (hN : DegreeGateBelowCandidate e u n)
    (hTm : DegreeGatePositiveSpine C s m.1) (hTn : DegreeGatePositiveSpine C s n.1)
    (hW : ∀ o∈offFreshCompleteConeRoster (degreeGateDirectRoster T (d+1) e p) e m n,
      degreeGateFiniteConeFailure T (d+1) e C (degreeGateIncoming C s o.1) o) :
    offFreshNativeMixedBit T (d+1) e p C s m n=(-1:ℝ)^(m.1.length+n.1.length+2) := by
  have hW' : ∀ o∈offFreshCompleteConeRoster (degreeGateDirectRoster T (d+1) e p) e n m,
    degreeGateFiniteConeFailure T (d+1) e C (degreeGateIncoming C s o.1) o := by
    intro o ho
    apply hW o
    simp only [offFreshCompleteConeRoster, degreeGateMixedOff, mem_insert, mem_filter] at ho ⊢
    rcases ho with h|h|⟨hO,hV,hN,hM⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨hO,hV.symm,hM,hN⟩)
  have hL := off_fresh_clean_candidate_branch_value T d e p C s t m n ht hm hM
    (off_fresh_below_excludes_other_root_cone e t u n hne hN) hTm hW
  have hR := off_fresh_clean_candidate_branch_value T d e p C s u n m hu hn hN
    (off_fresh_below_excludes_other_root_cone e u t m hne.symm hM) hTn hW'
  have hA : (∏ q∈((degreeGateFirstOffers T e p).erase t).erase u,
      degreeGateTruth (degreeGateCandidateFailure T d e C s q))=1 := by
    apply Finset.prod_eq_one
    intro q hq
    obtain ⟨hqu,hq⟩ := mem_erase.mp hq
    obtain ⟨hqt,hq⟩ := mem_erase.mp hq
    have hVis : DegreeGateSpineVisits e m.1 [] := by
      rcases m with ⟨W,z⟩
      cases W with
      | nil => rfl
      | cons a W =>
        obtain ⟨x,y⟩ := a
        exact Or.inl rfl
    have hF := off_fresh_full_witness_visited_factor T (d+1) e p C s m n []
      (by trivial) (by simp) (Or.inl hVis) hW q hq
      (off_fresh_below_excludes_other_root_cone e q t m hqt hM)
      (off_fresh_below_excludes_other_root_cone e q u n hqu hN)
    have hF' : degreeGateCandidateFailure T d e C s q := by
      simpa [degreeGateIncoming,degreeGateWordEnd,degreeGatePrependCandidate,Function.comp_def] using hF
    simp [degreeGateTruth,hF']
  have hK₁ (b : Bool) : degreeGateTwoMarkClock C m n b false =
      degreeGateOneMarkClock C m b := by
    funext z
    simp [degreeGateOneMarkClock,degreeGateTwoMarkClock]
  have hK₂ (b : Bool) : degreeGateTwoMarkClock C m n false b =
      degreeGateOneMarkClock C n b := by
    funext z
    simp [degreeGateOneMarkClock,degreeGateTwoMarkClock]
  unfold offFreshNativeMixedBit
  rw [degree_gate_native_fork_difference T d e p C s t u ht hu hne m n hM hN]
  dsimp only
  unfold degreeGateSingleBit at hL hR
  rw [hA,hK₁ true,hK₂ true]
  have hOff : degreeGateOneMarkClock C m false=degreeGateOneMarkClock C n false := by
    funext z
    simp [degree_gate_one_mark_clock_eq_off]
  rw [hK₁ false,hL,hOff,hR]
  rw [show m.1.length+n.1.length+2=(m.1.length+1)+(n.1.length+1) from by omega,one_mul,←pow_add]

#print axioms off_fresh_clean_distinct_fork_value
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
