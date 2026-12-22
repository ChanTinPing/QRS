module

public import TrueFourCycleIndependentOffFreshNativeTrimmedRelay
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- A literal recursive common prefix addressed in the private tree.
The base of the trunk is the actual fork response, not a free choice
of sign. Off-path A and sibling R are inserted for each common call. -/
inductive OffFreshNativeTrunk (T : Finset Offer) :
    ℕ→Edge→Option Offer→(DegreeGateWordOffer→ℝ)→ℝ→
      DegreeGateWordOffer→DegreeGateWordOffer→List ℝ→ℝ→Prop where
| stop (d : ℕ) (e : Edge) (p : Option Offer) (C : DegreeGateWordOffer→ℝ)
    (s : ℝ) (m n : DegreeGateWordOffer) :
    OffFreshNativeTrunk T d e p C s m n [] (offFreshNativeMixedBit T d e p C s m n)
| step (d : ℕ) (e : Edge) (p : Option Offer) (C : DegreeGateWordOffer→ℝ)
    (s : ℝ) (t : Offer) (l r : Edge)
    (ht : t∈degreeGateFirstOffers T e p)
    (hPair : degreeGateFirstChildren e t={l,r}) (hDistinct : l≠r)
    (m n : DegreeGateWordOffer) (hc : 0≤C ([],t))
    (R : List ℝ) (Y : ℝ)
    (hRest : OffFreshNativeTrunk T d l (some t)
      (C∘degreeGatePrependCandidate [(t,l)]) (C ([],t)) m n R Y) :
    OffFreshNativeTrunk T (d+1) e p C s
      (degreeGatePrependCandidate [(t,l)] m) (degreeGatePrependCandidate [(t,l)] n) ((
        let A := ∏ q∈(degreeGateFirstOffers T e p).erase t,
          degreeGateTruth (degreeGateCandidateFailure T d e C s q)
        let V := degreeGateTruth (degreeGateDirectSurvives T d r (some t)
          (C∘degreeGatePrependCandidate [(t,r)]) (C ([],t)))
        let H := if 0<C ([],t) ∧ C ([],t)≤s then A*V else 0
        H)::R) Y

theorem off_fresh_native_trunk_signed_sound
    {T : Finset Offer} {d : ℕ} {e : Edge} {p : Option Offer}
    {C : DegreeGateWordOffer→ℝ} {s : ℝ} {m n : DegreeGateWordOffer}
    {R : List ℝ} {Y : ℝ}
    (hp : OffFreshNativeTrunk T d e p C s m n R Y) :
    offFreshNativeMixedBit T d e p C s m n=(-1:ℝ)^R.length*(R.prod*Y) := by
  induction hp with
  | stop d e p C s m n => simp
  | step d e p C s t l r ht hPair hDistinct m n hc R Y hRest ih =>
    rw [off_fresh_native_trimmed_shared_relay T d e p C s t l r ht hPair hDistinct m n hc]
    simp only [List.length_cons,List.prod_cons,pow_succ]
    by_cases h : 0<C ([],t) ∧ C ([],t)≤s
    · rw [ite_eq_left h,ite_eq_left h,ih]
      ring
    · rw [ite_eq_right h,ite_eq_right h]
      simp

#print axioms off_fresh_native_trunk_signed_sound
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
