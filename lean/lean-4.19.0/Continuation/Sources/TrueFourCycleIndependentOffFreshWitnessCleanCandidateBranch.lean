module

public import TrueFourCycleIndependentOffFreshWitnessCleanSharedFork
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- Exact clean local branch factor before the untouched parent
row. The other formal switch must be outside this branch, not have
a globally distinct physical offer type. -/
theorem off_fresh_clean_candidate_branch_value
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (C : DegreeGateWordOffer→ℝ) (s : ℝ) (t : Offer)
    (m n : DegreeGateWordOffer) (ht : t∈degreeGateFirstOffers T e p)
    (hm : m∈degreeGateDirectRoster T (d+1) e p)
    (hBelow : DegreeGateBelowCandidate e t m)
    (hAway : ¬DegreeGateClockCone ([],t) n)
    (hTime : DegreeGatePositiveSpine C s m.1)
    (hW : ∀ o∈offFreshCompleteConeRoster (degreeGateDirectRoster T (d+1) e p) e m n,
      degreeGateFiniteConeFailure T (d+1) e C (degreeGateIncoming C s o.1) o) :
    degreeGateSingleBit (fun b=>degreeGateTruth
      (degreeGateCandidateFailure T d e (degreeGateOneMarkClock C m b) s t)) =
      (-1:ℝ)^(m.1.length+1) := by
  rcases hBelow with hM|⟨l,hl,⟨W,hW'⟩⟩
  · subst m
    have hf := hW ([],t) (by simp [offFreshCompleteConeRoster])
    have hf' : degreeGateCandidateFailure T d e C s t := by
      simpa [degreeGateFiniteConeFailure,degreeGateGlobalCandidateFailure,
        degreeGateIncoming,degreeGateWordEnd,degreeGatePrependCandidate,Function.comp_def] using hf
    rw [degree_gate_signed_single_terminal T d e C s t]
    simp [degreeGateTruth,hf']
  · let m' : DegreeGateWordOffer := (W,m.2)
    have he : degreeGatePrependCandidate [(t,l)] m'=m := Prod.ext hW' rfl
    rw [←he] at hm hTime hW ⊢
    have heT : e∈t.edges := (mem_filter.mp ht).2.2
    obtain ⟨r,hPair,hNe⟩ := off_fresh_actual_child_has_sibling T e t l heT hl
    have hr : r∈degreeGateFirstChildren e t := by rw [hPair]; simp
    have hAllow : degreeGateAllowedWord T e p [(t,r)] := by
      obtain ⟨hT,hP,hE⟩ := mem_filter.mp ht
      obtain ⟨hrNe,hrE⟩ := mem_erase.mp hr
      exact ⟨hT,hP,hE,List.mem_toFinset.mp hrE,hrNe,trivial⟩
    have hNoM : ¬List.IsPrefix [(t,r)] (degreeGatePrependCandidate [(t,l)] m').1 :=
      fun h=>degree_gate_two_distinct_suffixes t l r hNe _ ⟨List.prefix_append _ _,h⟩
    have hNoN (v : Edge) : ¬List.IsPrefix [(t,v)] n.1 :=
      fun h=>hAway (Or.inr ⟨v,h⟩)
    have hVis : DegreeGateSpineVisits e (degreeGatePrependCandidate [(t,l)] m').1 [(t,r)] :=
      Or.inr (Or.inl ⟨r,hr,rfl⟩)
    have hRS := off_fresh_full_witness_sibling_survives T (d+1) e p C s _ n [(t,r)]
      hAllow (Or.inl hVis) (fun u=>⟨off_fresh_cone_absent_if_not_word_prefix _ _ hNoM u,
        off_fresh_cone_absent_if_not_word_prefix _ _ (hNoN r) u⟩) hW
    have hR : degreeGateTruth (degreeGateDirectSurvives T d r (some t)
        (C∘degreeGatePrependCandidate [(t,r)]) (C ([],t)))=1 := by
      have hRS' : degreeGateDirectSurvives T d r (some t)
          (C∘degreeGatePrependCandidate [(t,r)]) (C ([],t)) := by
        simpa [degreeGateIncoming,degreeGateWordEnd,degreeGateWordLast] using hRS
      simp [degreeGateTruth,hRS']
    change 0<C ([],t) ∧ C ([],t)≤s ∧
      DegreeGatePositiveSpine (C∘degreeGatePrependCandidate [(t,l)]) (C ([],t)) m'.1 at hTime
    have hLow := off_fresh_single_child_full_witness T d e p C s t l ht hl m' n (hNoN l) hW
    have hm' := (degree_gate_direct_child_roster T d e p t l ht hl m').mp hm
    have hBit := off_fresh_clean_single_arm_value T d l (some t)
      (C∘degreeGatePrependCandidate [(t,l)]) (C ([],t)) m' hm' hTime.2.2 hLow
    rw [degree_gate_signed_single_child T d e C s t l r hPair hNe
      (degreeGatePrependCandidate [(t,l)] m') (List.prefix_append _ _) hTime.1 hTime.2.1]
    simp only [hR, off_fresh_one_toggle_prepend]
    change (-1:ℝ) * offFreshNativeSingleBit T d l (some t)
      (C∘degreeGatePrependCandidate [(t,l)]) (C ([],t)) m' = (-1:ℝ)^(m'.1.length+1+1)
    rw [hBit, pow_succ _ (m'.1.length+1), mul_comm]

#print axioms off_fresh_clean_candidate_branch_value
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
