module

public import BookPrivateCavitySameMStaticTrueDegreeGateDirectPrivate
public import BookPrivateCavitySameMStaticTrueDegreeGateRelay
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

def degreeGateCandidateFailure (T : Finset Offer) (d : ℕ) (e : Edge)
    (C : DegreeGateWordOffer→ℝ) (s : ℝ) (t : Offer) : Prop :=
    ¬(C ([],t)=0 ∨ (0<C ([],t) ∧ C ([],t)≤s ∧
      ∀ r∈degreeGateFirstChildren e t,
      degreeGateDirectSurvives T d r (some t) (C∘degreeGatePrependCandidate [(t,r)]) (C ([],t))))

def DegreeGateBelowCandidate (e : Edge) (t : Offer) (q : DegreeGateWordOffer) : Prop :=
  q=([],t) ∨ ∃ r∈degreeGateFirstChildren e t,List.IsPrefix [(t,r)] q.1

theorem degree_gate_direct_survives_congr (T : Finset Offer) (d : ℕ) (e : Edge)
    (p : Option Offer) (C D : DegreeGateWordOffer→ℝ) (s : ℝ)
    (H : ∀ q∈degreeGateDirectRoster T d e p,C q=D q) :
    degreeGateDirectSurvives T d e p C s ↔ degreeGateDirectSurvives T d e p D s := by
  induction d generalizing e p C D s with
  | zero => rfl
  | succ d ih =>
    unfold degreeGateDirectSurvives
    apply forall_congr'
    intro t
    apply forall_congr'
    intro ht
    have hHead := H ([],t) ((degree_gate_direct_root_offer T d e p t).mpr ht)
    rw [hHead]
    apply not_congr
    apply or_congr Iff.rfl
    apply and_congr Iff.rfl
    apply and_congr Iff.rfl
    apply forall₂_congr
    intro r hr
    apply ih
    intro q hq
    exact H _ ((degree_gate_direct_child_roster T d e p t r ht hr q).mpr hq)

theorem degree_gate_candidate_failure_congr (T : Finset Offer) (d : ℕ) (e : Edge)
    (C D : DegreeGateWordOffer→ℝ) (s : ℝ) (t : Offer)
    (h : ∀ q,DegreeGateBelowCandidate e t q→ C q=D q) :
    degreeGateCandidateFailure T d e C s t ↔ degreeGateCandidateFailure T d e D s t := by
  unfold degreeGateCandidateFailure
  rw [h ([],t) (Or.inl rfl)]
  apply not_congr
  apply or_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply forall₂_congr
  intro r hr
  apply degree_gate_direct_survives_congr
  intro q _
  exact h _ (Or.inr ⟨r,hr,List.prefix_append _ _⟩)

theorem degree_gate_first_branch_exclusive (e : Edge) (t u : Offer) (ht : t≠u)
    (q : DegreeGateWordOffer) :
    ¬(DegreeGateBelowCandidate e t q ∧ DegreeGateBelowCandidate e u q) := by
  rintro ⟨hl,hr⟩
  rcases hl with rfl|⟨r,_,hr1⟩
  · rcases hr with he|⟨x,_,hx⟩
    · exact ht (congrArg Prod.snd he)
    · simp at hx
  · rcases hr with rfl|⟨x,_,hx⟩
    · simp at hr1
    · obtain ⟨A,ha⟩ := hr1
      obtain ⟨B,hb⟩ := hx
      have he : (t,r)::A=(u,x)::B := ha.trans hb.symm
      exact ht (congrArg Prod.fst (List.cons.inj he |>.1))

def degreeGateTruth (P : Prop) : ℝ := if P then 1 else 0

theorem degree_gate_truth_product {I : Type*} (A : Finset I) (P : I→Prop) :
    degreeGateTruth (∀ i∈A,P i)=∏ i∈A,degreeGateTruth (P i) := by
  induction A using Finset.induction_on with
  | empty => simp [degreeGateTruth]
  | insert a A ha ih =>
    rw [Finset.prod_insert ha,←ih,forall_mem_insert]
    by_cases h : P a <;> simp [degreeGateTruth,h]

theorem degree_gate_root_factor_product (T : Finset Offer) (d : ℕ) (e : Edge)
    (p : Option Offer) (C : DegreeGateWordOffer→ℝ) (s : ℝ) :
    degreeGateTruth (degreeGateDirectSurvives T (d+1) e p C s) =
      ∏ t∈degreeGateFirstOffers T e p,degreeGateTruth (degreeGateCandidateFailure T d e C s t) :=
  degree_gate_truth_product _ _

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
