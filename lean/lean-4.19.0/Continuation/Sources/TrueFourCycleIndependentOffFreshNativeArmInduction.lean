module

public import TrueFourCycleIndependentOffFreshNativeSingleArm
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- A finite single-arm relay, retaining each inactive sibling and the exact base response. -/
inductive OffFreshNativeArm (T : Finset Offer) :
    ℕ→Edge→Option Offer→(DegreeGateWordOffer→ℝ)→ℝ→
      DegreeGateWordOffer→List ℝ→ℝ→Prop where
| stop (d : ℕ) (e : Edge) (p : Option Offer) (C : DegreeGateWordOffer→ℝ)
    (s : ℝ) (t : Offer) (ht : t∈degreeGateFirstOffers T e p) :
    OffFreshNativeArm T (d+1) e p C s ([],t)
      [∏ q∈(degreeGateFirstOffers T e p).erase t,
        degreeGateTruth (degreeGateCandidateFailure T d e C s q)]
      (degreeGateTruth (degreeGateCandidateFailure T d e C s t))
| step (d : ℕ) (e : Edge) (p : Option Offer) (C : DegreeGateWordOffer→ℝ)
    (s : ℝ) (t : Offer) (l r : Edge)
    (ht : t∈degreeGateFirstOffers T e p)
    (hPair : degreeGateFirstChildren e t={l,r}) (hDistinct : l≠r)
    (m : DegreeGateWordOffer)
    (R : List ℝ) (Y : ℝ)
    (hRest : OffFreshNativeArm T d l (some t)
      (C∘degreeGatePrependCandidate [(t,l)]) (C ([],t)) m R Y) :
    OffFreshNativeArm T (d+1) e p C s
      (degreeGatePrependCandidate [(t,l)] m) ((
        let A := ∏ q∈(degreeGateFirstOffers T e p).erase t,
          degreeGateTruth (degreeGateCandidateFailure T d e C s q)
        let V := degreeGateTruth (degreeGateDirectSurvives T d r (some t)
          (C∘degreeGatePrependCandidate [(t,r)]) (C ([],t)))
        let H := if 0<C ([],t) ∧ C ([],t)≤s then A*V else 0
        H)::R) Y

theorem off_fresh_native_arm_signed_sound
    {T : Finset Offer} {d : ℕ} {e : Edge} {p : Option Offer}
    {C : DegreeGateWordOffer→ℝ} {s : ℝ} {m : DegreeGateWordOffer}
    {R : List ℝ} {Y : ℝ}
    (hp : OffFreshNativeArm T d e p C s m R Y) :
    offFreshNativeSingleBit T d e p C s m=(-1:ℝ)^R.length*(R.prod*Y) := by
  induction hp with
  | stop d e p C s t ht =>
    rw [off_fresh_native_terminal_single T d e p C s t ht]
    dsimp
    ring
  | step d e p C s t l r ht hPair hDistinct m R Y hRest ih =>
    rw [off_fresh_native_single_arm_relay T d e p C s t l r ht hPair hDistinct m]
    simp only [List.length_cons,List.prod_cons,pow_succ]
    by_cases h : 0<C ([],t) ∧ C ([],t)≤s
    · simp only [ite_eq_left h,ih]
      ring
    · simp [h]

#print axioms off_fresh_native_arm_signed_sound
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
