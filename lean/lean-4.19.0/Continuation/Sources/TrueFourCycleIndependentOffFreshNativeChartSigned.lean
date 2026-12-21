module

public import TrueFourCycleIndependentOffFreshNativeArmInduction
public import TrueFourCycleIndependentOffFreshNativeTrunkInduction
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- Exact four-world value when the common trunk terminates at a live
candidate with one marked arm in each of its distinct children.
The two arm lengths include their named terminal switches. -/
theorem off_fresh_native_chart_signed
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (C : DegreeGateWordOffer→ℝ) (s : ℝ) (t : Offer) (l r : Edge)
    (ht : t∈degreeGateFirstOffers T e p)
    (hPair : degreeGateFirstChildren e t={l,r}) (hDistinct : l≠r)
    (m n : DegreeGateWordOffer) (hc0 : 0<C ([],t)) (hcS : C ([],t)≤s)
    (L R : List ℝ) (U V : ℝ)
    (hL : OffFreshNativeArm T d l (some t)
      (C∘degreeGatePrependCandidate [(t,l)]) (C ([],t)) m L U)
    (hR : OffFreshNativeArm T d r (some t)
      (C∘degreeGatePrependCandidate [(t,r)]) (C ([],t)) n R V)
    {D : ℕ} {E : Edge} {P : Option Offer} {X : DegreeGateWordOffer→ℝ} {S : ℝ}
    {M N : DegreeGateWordOffer} (K : List ℝ)
    (hK : OffFreshNativeTrunk T D E P X S M N K
      (offFreshNativeMixedBit T (d+1) e p C s
        (degreeGatePrependCandidate [(t,l)] m)
        (degreeGatePrependCandidate [(t,r)] n))) :
    let A := ∏ q∈(degreeGateFirstOffers T e p).erase t,
      degreeGateTruth (degreeGateCandidateFailure T d e C s q)
    offFreshNativeMixedBit T D E P X S M N =
      (-1:ℝ)^(K.length+L.length+R.length+1) * (K.prod*A*L.prod*R.prod*U*V) := by
  intro A
  rw [off_fresh_native_trunk_signed_sound hK,
      off_fresh_native_trimmed_split T d e p C s t l r ht hPair hDistinct m n hc0 hcS,
      off_fresh_native_arm_signed_sound hL, off_fresh_native_arm_signed_sound hR]
  simp only [pow_add, pow_one]
  dsimp only [A]
  ring

#print axioms off_fresh_native_chart_signed
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
