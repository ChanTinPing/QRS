module

public import TrueFourCycleIndependentOffFreshNativeTrimmedRelay
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

def offFreshNativeSingleBit (T : Finset Offer) (d : ℕ) (e : Edge)
    (p : Option Offer) (C : DegreeGateWordOffer→ℝ) (s : ℝ)
    (m : DegreeGateWordOffer) : ℝ :=
  degreeGateSingleBit (fun a=>degreeGateTruth
    (degreeGateDirectSurvives T d e p (degreeGateOneMarkClock C m a) s))

/-- The last shared candidate's two children receive their own
trimmed single toggles. The sibling switch is absent from either
projected tape. No assertion of clock independence is needed in
this deterministic four-world identity. -/
theorem off_fresh_native_trimmed_split
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (C : DegreeGateWordOffer→ℝ) (s : ℝ) (t : Offer) (l r : Edge)
    (ht : t∈degreeGateFirstOffers T e p)
    (hPair : degreeGateFirstChildren e t={l,r}) (hDistinct : l≠r)
    (m n : DegreeGateWordOffer) (hc0 : 0<C ([],t)) (hcS : C ([],t)≤s) :
    let H := [(t,l)]
    let J := [(t,r)]
    let A := ∏ q∈(degreeGateFirstOffers T e p).erase t,
      degreeGateTruth (degreeGateCandidateFailure T d e C s q)
    offFreshNativeMixedBit T (d+1) e p C s (degreeGatePrependCandidate H m)
      (degreeGatePrependCandidate J n) =
    -A * offFreshNativeSingleBit T d l (some t) (C∘degreeGatePrependCandidate H) (C ([],t)) m
      * offFreshNativeSingleBit T d r (some t) (C∘degreeGatePrependCandidate J) (C ([],t)) n := by
  intro H J A
  let m' := degreeGatePrependCandidate H m
  let n' := degreeGatePrependCandidate J n
  have hm : List.IsPrefix H m'.1 := List.prefix_append _ _
  have hn : List.IsPrefix J n'.1 := List.prefix_append _ _
  have hm' : ¬List.IsPrefix J m'.1 :=
    fun h=>degree_gate_two_distinct_suffixes t l r hDistinct m'.1 ⟨hm,h⟩
  have hn' : ¬List.IsPrefix H n'.1 :=
    fun h=>degree_gate_two_distinct_suffixes t l r hDistinct n'.1 ⟨h,hn⟩
  have h := off_fresh_native_shared_candidate_split T d e p C s t l r ht
    hPair hDistinct m' n' hm hn hc0 hcS
  have hL (b : Bool) : degreeGateTwoMarkClock C m' n' b false∘degreeGatePrependCandidate H =
      degreeGateOneMarkClock (C∘degreeGatePrependCandidate H) m b :=
    off_fresh_two_toggle_prepend_one_child C H m n' b false hn'
  have hR (b : Bool) : degreeGateTwoMarkClock C m' n' false b∘degreeGatePrependCandidate J =
      degreeGateOneMarkClock (C∘degreeGatePrependCandidate J) n b :=
    off_fresh_two_toggle_prepend_other_child C J m' n false b hm'
  dsimp only at h
  dsimp only [H,J] at hL hR
  rw [hL true,hL false,hR true,hR false] at h
  exact h

/-- The terminal named switch has one exact minus sign multiplied by
its ordinary failure; no selected probability is erased. -/
theorem off_fresh_native_terminal_single
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (C : DegreeGateWordOffer→ℝ) (s : ℝ) (t : Offer)
    (ht : t∈degreeGateFirstOffers T e p) :
    let A := ∏ q∈(degreeGateFirstOffers T e p).erase t,
      degreeGateTruth (degreeGateCandidateFailure T d e C s q)
    offFreshNativeSingleBit T (d+1) e p C s ([],t) =
      -A*degreeGateTruth (degreeGateCandidateFailure T d e C s t) := by
  intro A
  unfold offFreshNativeSingleBit
  rw [degree_gate_signed_single_root T d e p C s t ht ([],t) (Or.inl rfl),
    degree_gate_signed_single_terminal T d e C s t]
  ring

#print axioms off_fresh_native_trimmed_split
#print axioms off_fresh_native_terminal_single
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
