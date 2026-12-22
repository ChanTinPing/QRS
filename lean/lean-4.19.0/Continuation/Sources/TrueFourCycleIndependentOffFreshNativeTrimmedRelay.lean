module

public import TrueFourCycleIndependentOffFreshToggleReindex
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

def offFreshNativeMixedBit (T : Finset Offer) (d : ℕ) (e : Edge)
    (p : Option Offer) (C : DegreeGateWordOffer→ℝ) (s : ℝ)
    (m n : DegreeGateWordOffer) : ℝ :=
  degreeGateSecondBit (fun a b=>degreeGateTruth
    (degreeGateDirectSurvives T d e p (degreeGateTwoMarkClock C m n a b) s))

/-- Peel one common physical positive candidate and reindex both
trailing marks on its literal child tape. A zero-time or too-late
shared clock has zero mixed response. -/
theorem off_fresh_native_trimmed_shared_relay
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (C : DegreeGateWordOffer→ℝ) (s : ℝ) (t : Offer) (l r : Edge)
    (ht : t∈degreeGateFirstOffers T e p)
    (hPair : degreeGateFirstChildren e t={l,r}) (hDistinct : l≠r)
    (m n : DegreeGateWordOffer) (hc : 0≤C ([],t)) :
    let H := [(t,l)]
    let A := ∏ q∈(degreeGateFirstOffers T e p).erase t,
      degreeGateTruth (degreeGateCandidateFailure T d e C s q)
    let R := degreeGateTruth (degreeGateDirectSurvives T d r (some t)
      (C∘degreeGatePrependCandidate [(t,r)]) (C ([],t)))
    offFreshNativeMixedBit T (d+1) e p C s (degreeGatePrependCandidate H m)
      (degreeGatePrependCandidate H n) =
    if 0<C ([],t) ∧ C ([],t)≤s then
      -(A*R)*offFreshNativeMixedBit T d l (some t) (C∘degreeGatePrependCandidate H)
        (C ([],t)) m n else 0 := by
  intro H A R
  let m' := degreeGatePrependCandidate H m
  let n' := degreeGatePrependCandidate H n
  have hP₁ : List.IsPrefix [(t,l)] m'.1 := List.prefix_append _ _
  have hP₂ : List.IsPrefix [(t,l)] n'.1 := List.prefix_append _ _
  by_cases h : 0<C ([],t) ∧ C ([],t)≤s
  · rw [ite_eq_left h]
    have J := off_fresh_native_shared_root_relay T d e p C s t l r ht hPair
      hDistinct m' n' hP₁ hP₂ h.1 h.2
    unfold offFreshNativeMixedBit
    simpa only [m',n',H,off_fresh_two_toggle_prepend] using J
  · rw [ite_eq_right h]
    have hl : l∈degreeGateFirstChildren e t := by rw [hPair]; simp
    have hM : DegreeGateBelowCandidate e t m' := Or.inr ⟨l,hl,hP₁⟩
    have hN : DegreeGateBelowCandidate e t n' := Or.inr ⟨l,hl,hP₂⟩
    have hm0 : ([],t)≠m' := fun he=>by rw [←he] at hP₁; simp at hP₁
    have hn0 : ([],t)≠n' := fun he=>by rw [←he] at hP₂; simp at hP₂
    unfold offFreshNativeMixedBit
    rw [off_fresh_native_common_root_factor T d e p C s t ht m' n' hM hN]
    have hB : degreeGateSecondBit (fun a b=>degreeGateTruth (degreeGateCandidateFailure T d e
        (degreeGateTwoMarkClock C m' n' a b) s t))=0 := by
      by_cases hL : s<C ([],t)
      · exact degree_gate_candidate_late_relay_zero T d e C s t m' n' hm0 hn0 hL
      · have hZ : C ([],t)=0 := by
          have hPos : ¬0<C ([],t) := fun hp=>h ⟨hp,le_of_not_gt hL⟩
          exact le_antisymm (le_of_not_gt hPos) hc
        simp [degreeGateSecondBit,degreeGateTruth,degreeGateCandidateFailure,
          degreeGateTwoMarkClock,hm0,hn0,hZ]
    rw [hB,mul_zero]

#print axioms off_fresh_native_trimmed_shared_relay
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
