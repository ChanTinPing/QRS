module

public import TrueFourCycleIndependentOffFreshNativeCommonRoot
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- One true positive shared trunk step, exposing the remaining
two-mark mixed bit on the actual shared child. The unchosen sibling
retains its true survival factor in the same tape. -/
theorem off_fresh_native_shared_root_relay
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (C : DegreeGateWordOffer→ℝ) (s : ℝ) (t : Offer) (l r : Edge)
    (ht : t∈degreeGateFirstOffers T e p)
    (hPair : degreeGateFirstChildren e t={l,r}) (hDistinct : l≠r)
    (m n : DegreeGateWordOffer) (hm : List.IsPrefix [(t,l)] m.1)
    (hn : List.IsPrefix [(t,l)] n.1)
    (hc0 : 0<C ([],t)) (hcS : C ([],t)≤s) :
    let K := degreeGateTwoMarkClock C m n
    let A := ∏ q∈(degreeGateFirstOffers T e p).erase t,
      degreeGateTruth (degreeGateCandidateFailure T d e C s q)
    let L := fun a b=>degreeGateTruth (degreeGateDirectSurvives T d l (some t)
      (K a b∘degreeGatePrependCandidate [(t,l)]) (C ([],t)))
    let R := degreeGateTruth (degreeGateDirectSurvives T d r (some t)
      (C∘degreeGatePrependCandidate [(t,r)]) (C ([],t)))
    degreeGateSecondBit (fun a b=>degreeGateTruth
      (degreeGateDirectSurvives T (d+1) e p (K a b) s)) =
    -(A*R)*degreeGateSecondBit L := by
  intro K A L R
  have hl : l∈degreeGateFirstChildren e t := by rw [hPair]; simp
  have hM : DegreeGateBelowCandidate e t m := Or.inr ⟨l,hl,hm⟩
  have hN : DegreeGateBelowCandidate e t n := Or.inr ⟨l,hl,hn⟩
  have H := off_fresh_native_common_root_factor T d e p C s t ht m n hM hN
  change degreeGateSecondBit (fun a b=>degreeGateTruth
    (degreeGateDirectSurvives T (d+1) e p (K a b) s)) =
    A*degreeGateSecondBit (fun a b=>degreeGateTruth
      (degreeGateCandidateFailure T d e (K a b) s t)) at H
  rw [H]
  have J := degree_gate_candidate_shared_child_relay T d e C s t l r hPair hDistinct m n hm hn hc0 hcS
  change degreeGateSecondBit (fun a b=>degreeGateTruth
    (degreeGateCandidateFailure T d e (K a b) s t))=-R*degreeGateSecondBit L at J
  rw [J]
  ring

/-- One common positive offer but its two marked coordinates lie in
different child calls. Both child factors are evaluated at that
one actual offer clock, with the single additional minus sign. -/
theorem off_fresh_native_shared_candidate_split
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (C : DegreeGateWordOffer→ℝ) (s : ℝ) (t : Offer) (l r : Edge)
    (ht : t∈degreeGateFirstOffers T e p)
    (hPair : degreeGateFirstChildren e t={l,r}) (hDistinct : l≠r)
    (m n : DegreeGateWordOffer) (hm : List.IsPrefix [(t,l)] m.1)
    (hn : List.IsPrefix [(t,r)] n.1)
    (hc0 : 0<C ([],t)) (hcS : C ([],t)≤s) :
    let K := degreeGateTwoMarkClock C m n
    let A := ∏ q∈(degreeGateFirstOffers T e p).erase t,
      degreeGateTruth (degreeGateCandidateFailure T d e C s q)
    let L := fun a=>degreeGateTruth (degreeGateDirectSurvives T d l (some t)
      (K a false∘degreeGatePrependCandidate [(t,l)]) (C ([],t)))
    let R := fun b=>degreeGateTruth (degreeGateDirectSurvives T d r (some t)
      (K false b∘degreeGatePrependCandidate [(t,r)]) (C ([],t)))
    degreeGateSecondBit (fun a b=>degreeGateTruth
      (degreeGateDirectSurvives T (d+1) e p (K a b) s)) =
    -A*(L true-L false)*(R true-R false) := by
  intro K A L R
  have hl : l∈degreeGateFirstChildren e t := by rw [hPair]; simp
  have hr : r∈degreeGateFirstChildren e t := by rw [hPair]; simp
  have hM : DegreeGateBelowCandidate e t m := Or.inr ⟨l,hl,hm⟩
  have hN : DegreeGateBelowCandidate e t n := Or.inr ⟨r,hr,hn⟩
  have H := off_fresh_native_common_root_factor T d e p C s t ht m n hM hN
  change degreeGateSecondBit (fun a b=>degreeGateTruth
    (degreeGateDirectSurvives T (d+1) e p (K a b) s)) =
    A*degreeGateSecondBit (fun a b=>degreeGateTruth
      (degreeGateCandidateFailure T d e (K a b) s t)) at H
  rw [H]
  have J := degree_gate_candidate_child_fork T d e C s t l r hPair hDistinct m n hm hn hc0 hcS
  change degreeGateSecondBit (fun a b=>degreeGateTruth
    (degreeGateCandidateFailure T d e (K a b) s t))=-(L true-L false)*(R true-R false) at J
  rw [J]
  ring

#print axioms off_fresh_native_shared_root_relay
#print axioms off_fresh_native_shared_candidate_split
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
