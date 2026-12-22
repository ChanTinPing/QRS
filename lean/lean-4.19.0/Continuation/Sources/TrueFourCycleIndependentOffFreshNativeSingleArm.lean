module

public import TrueFourCycleIndependentOffFreshNativeTrimmedFork
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- Positive single arm after the last shared fork: descent on the
real child tape gives one minus, with actual inactive sibling factor.
A zero or late clock is a stop, never a sign flip at an uninvoked arm. -/
theorem off_fresh_native_single_arm_relay
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (C : DegreeGateWordOffer→ℝ) (s : ℝ) (t : Offer) (l r : Edge)
    (ht : t∈degreeGateFirstOffers T e p)
    (hPair : degreeGateFirstChildren e t={l,r}) (hDistinct : l≠r)
    (m : DegreeGateWordOffer) :
    let H := [(t,l)]
    let A := ∏ q∈(degreeGateFirstOffers T e p).erase t,
      degreeGateTruth (degreeGateCandidateFailure T d e C s q)
    let R := degreeGateTruth (degreeGateDirectSurvives T d r (some t)
      (C∘degreeGatePrependCandidate [(t,r)]) (C ([],t)))
    offFreshNativeSingleBit T (d+1) e p C s (degreeGatePrependCandidate H m) =
      if 0<C ([],t) ∧ C ([],t)≤s then
        -(A*R)*offFreshNativeSingleBit T d l (some t) (C∘degreeGatePrependCandidate H)
          (C ([],t)) m else 0 := by
  intro H A R
  let m' := degreeGatePrependCandidate H m
  have hp : List.IsPrefix [(t,l)] m'.1 := List.prefix_append _ _
  have hl : l∈degreeGateFirstChildren e t := by rw [hPair]; simp
  have hm' : DegreeGateBelowCandidate e t m' := Or.inr ⟨l,hl,hp⟩
  unfold offFreshNativeSingleBit
  rw [degree_gate_signed_single_root T d e p C s t ht m' hm']
  by_cases hv : 0<C ([],t) ∧ C ([],t)≤s
  · rw [ite_eq_left hv,degree_gate_signed_single_child T d e C s t l r hPair hDistinct m' hp hv.1 hv.2]
    simp only [m',H,off_fresh_one_toggle_prepend]
    ring
  · rw [ite_eq_right hv]
    have hNe : ([],t)≠m' := fun he=>by rw [←he] at hp; simp at hp
    have hQ (a : Bool) : degreeGateOneMarkClock C m' a ([],t)=C ([],t) :=
      degree_gate_one_mark_clock_inactive C m' _ _ hNe
    have hEq (a : Bool) :
        degreeGateTruth (degreeGateCandidateFailure T d e (degreeGateOneMarkClock C m' a) s t) =
        degreeGateTruth (C ([],t)≠0) := by
      unfold degreeGateCandidateFailure
      rw [hQ]
      have hF : ¬(0<C ([],t) ∧ C ([],t)≤s ∧
          ∀ z∈degreeGateFirstChildren e t,degreeGateDirectSurvives T d z (some t)
            (degreeGateOneMarkClock C m' a ∘ degreeGatePrependCandidate [(t,z)]) (C ([],t))) :=
        fun h=>hv ⟨h.1,h.2.1⟩
      apply congrArg degreeGateTruth
      exact propext ⟨fun h z=>h (Or.inl z),fun h z=>z.elim h hF⟩
    simp only [degreeGateSingleBit,hEq,sub_self,mul_zero]

#print axioms off_fresh_native_single_arm_relay
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
