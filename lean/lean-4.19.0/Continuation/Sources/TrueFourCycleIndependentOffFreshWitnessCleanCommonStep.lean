module

public import TrueFourCycleIndependentOffFreshWitnessCommonChild
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

private theorem off_fresh_wrong_first_candidate
    (q t : Offer) (r : Edge) (m : DegreeGateWordOffer) (h : q≠t) :
    ¬DegreeGateClockCone ([],q) (degreeGatePrependCandidate [(t,r)] m) := by
  rintro (he|⟨u,Z,hZ⟩)
  · have hL := congrArg Prod.fst he
    simp [degreeGatePrependCandidate] at hL
  · change (q,u)::Z=(t,r)::m.1 at hZ
    exact h (congrArg Prod.fst (List.cons.inj hZ).1)

/-- At a common active step the *same* global witness pays the parent
row and the actual unchosen sibling. Together with its restriction
to the shared child, the native four-world value simply flips sign. -/
theorem off_fresh_clean_common_step
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (C : DegreeGateWordOffer→ℝ) (s : ℝ) (t : Offer) (l r : Edge)
    (ht : t∈degreeGateFirstOffers T e p)
    (hPair : degreeGateFirstChildren e t={l,r}) (hDistinct : l≠r)
    (m n : DegreeGateWordOffer) (hc : 0<C ([],t) ∧ C ([],t)≤s) :
    let H := [(t,l)]
    let M := degreeGatePrependCandidate H m
    let N := degreeGatePrependCandidate H n
    (∀ o∈offFreshCompleteConeRoster (degreeGateDirectRoster T (d+1) e p) e M N,
      degreeGateFiniteConeFailure T (d+1) e C (degreeGateIncoming C s o.1) o) →
    offFreshNativeMixedBit T (d+1) e p C s M N =
      -offFreshNativeMixedBit T d l (some t) (C∘degreeGatePrependCandidate H) (C ([],t)) m n := by
  intro H M N hW
  have hRow : (∏ q∈(degreeGateFirstOffers T e p).erase t,
      degreeGateTruth (degreeGateCandidateFailure T d e C s q))=1 := by
    apply Finset.prod_eq_one
    intro q hq
    obtain ⟨hne,hq⟩ := mem_erase.mp hq
    have hF := off_fresh_full_witness_visited_factor T (d+1) e p C s M N []
      (by trivial) (by simp) (Or.inl (Or.inl rfl)) hW q hq
      (off_fresh_wrong_first_candidate q t l m hne)
      (off_fresh_wrong_first_candidate q t l n hne)
    have hF' : degreeGateCandidateFailure T d e C s q := by
      simpa [degreeGateIncoming,degreeGateWordEnd,degreeGatePrependCandidate,Function.comp_def] using hF
    simp [degreeGateTruth,hF']
  have hR : r∈degreeGateFirstChildren e t := by rw [hPair]; simp
  have hRa : degreeGateAllowedWord T e p [(t,r)] := by
    obtain ⟨hT,hP,hE⟩ := mem_filter.mp ht
    obtain ⟨hrNe,hrE⟩ := mem_erase.mp hR
    exact ⟨hT,hP,hE,List.mem_toFinset.mp hrE,hrNe,trivial⟩
  have hRvis : DegreeGateSpineVisits e M.1 [(t,r)] :=
    Or.inr (Or.inl ⟨r,hR,rfl⟩)
  have hNo (m' : DegreeGateWordOffer) :
      ¬List.IsPrefix [(t,r)] (degreeGatePrependCandidate H m').1 :=
    fun h=>degree_gate_two_distinct_suffixes t l r hDistinct _ ⟨List.prefix_append _ _,h⟩
  have hRS := off_fresh_full_witness_sibling_survives T (d+1) e p C s M N [(t,r)] hRa
    (Or.inl hRvis) (fun u=>⟨off_fresh_cone_absent_if_not_word_prefix _ _ (hNo m) u,
      off_fresh_cone_absent_if_not_word_prefix _ _ (hNo n) u⟩) hW
  have hR' : degreeGateTruth (degreeGateDirectSurvives T d r (some t)
      (C∘degreeGatePrependCandidate [(t,r)]) (C ([],t)))=1 := by
    have hRs' : degreeGateDirectSurvives T d r (some t)
        (C∘degreeGatePrependCandidate [(t,r)]) (C ([],t)) := by
      simpa [degreeGateIncoming,degreeGateWordEnd,degreeGateWordLast] using hRS
    simp [degreeGateTruth,hRs']
  rw [off_fresh_native_trimmed_shared_relay T d e p C s t l r ht hPair hDistinct m n hc.1.le]
  simp only [H,if_pos hc,hRow,hR',one_mul,neg_mul]

#print axioms off_fresh_clean_common_step
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
