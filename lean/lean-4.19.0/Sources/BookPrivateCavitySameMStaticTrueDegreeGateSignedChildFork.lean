module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedFork
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_truth_not (P : Prop) : degreeGateTruth (¬P)=1-degreeGateTruth P := by
  by_cases h : P <;> simp [degreeGateTruth,h]

theorem degree_gate_truth_and (P Q : Prop) :
    degreeGateTruth (P∧Q)=degreeGateTruth P*degreeGateTruth Q := by
  by_cases h : P <;> by_cases k : Q <;> simp [degreeGateTruth,h,k]

theorem degree_gate_two_distinct_suffixes (t : Offer) (l r : Edge) (h : l≠r)
    (w : DegreeGateWord) : ¬(List.IsPrefix [(t,l)] w ∧ List.IsPrefix [(t,r)] w) := by
  rintro ⟨⟨L,hL⟩,⟨R,hR⟩⟩
  have H : (t,l)::L=(t,r)::R := hL.trans hR.symm
  exact h (congrArg Prod.snd (List.cons.inj H).1)

theorem degree_gate_candidate_child_fork (T : Finset Offer) (d : ℕ) (e : Edge)
    (C : DegreeGateWordOffer→ℝ) (s : ℝ) (t : Offer) (l r : Edge)
    (hPair : degreeGateFirstChildren e t={l,r}) (hDistinct : l≠r)
    (m n : DegreeGateWordOffer) (hm : List.IsPrefix [(t,l)] m.1) (hn : List.IsPrefix [(t,r)] n.1)
    (hc0 : 0<C ([],t)) (hcS : C ([],t)≤s) :
    let K := degreeGateTwoMarkClock C m n
    let L := fun a=>degreeGateTruth (degreeGateDirectSurvives T d l (some t)
      (K a false∘degreeGatePrependCandidate [(t,l)]) (C ([],t)))
    let R := fun b=>degreeGateTruth (degreeGateDirectSurvives T d r (some t)
      (K false b∘degreeGatePrependCandidate [(t,r)]) (C ([],t)))
    degreeGateSecondBit (fun a b=>degreeGateTruth (degreeGateCandidateFailure T d e (K a b) s t)) =
      -(L true-L false)*(R true-R false) := by
  intro K L R
  have hM : ([],t)≠m := fun h=>by rw [←h] at hm; simp at hm
  have hN : ([],t)≠n := fun h=>by rw [←h] at hn; simp at hn
  have hClk (a b : Bool) : K a b ([],t)=C ([],t) := by simp [K,degreeGateTwoMarkClock,hM,hN]
  have hLeft (a b : Bool) : degreeGateTruth (degreeGateDirectSurvives T d l (some t)
      (K a b∘degreeGatePrependCandidate [(t,l)]) (C ([],t)))=L a := by
    unfold L
    apply congrArg degreeGateTruth
    apply propext
    apply degree_gate_direct_survives_congr
    intro q _
    have hQ : degreeGatePrependCandidate [(t,l)] q≠n := by
      intro he
      have hf : List.IsPrefix [(t,l)] (degreeGatePrependCandidate [(t,l)] q).1 :=
        List.prefix_append _ _
      exact degree_gate_two_distinct_suffixes t l r hDistinct n.1 ⟨he ▸ hf,hn⟩
    simp [K,degreeGateTwoMarkClock,hQ]
  have hRight (a b : Bool) : degreeGateTruth (degreeGateDirectSurvives T d r (some t)
      (K a b∘degreeGatePrependCandidate [(t,r)]) (C ([],t)))=R b := by
    unfold R
    apply congrArg degreeGateTruth
    apply propext
    apply degree_gate_direct_survives_congr
    intro q _
    have hQ : degreeGatePrependCandidate [(t,r)] q≠m := by
      intro he
      have hf : List.IsPrefix [(t,r)] (degreeGatePrependCandidate [(t,r)] q).1 :=
        List.prefix_append _ _
      exact degree_gate_two_distinct_suffixes t l r hDistinct m.1 ⟨hm,he ▸ hf⟩
    simp [K,degreeGateTwoMarkClock,hQ]
  have hEq (a b : Bool) :
      degreeGateTruth (degreeGateCandidateFailure T d e (K a b) s t)=1-L a*R b := by
    unfold degreeGateCandidateFailure
    rw [hClk,hPair,forall_mem_insert]
    simp only [mem_singleton,forall_eq,hc0.ne',false_or,hc0,hcS,true_and]
    rw [degree_gate_truth_not,degree_gate_truth_and,hLeft,hRight]
  simp only [degreeGateSecondBit,hEq]
  ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
