module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedChildFork
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_candidate_shared_child_relay (T : Finset Offer) (d : ℕ) (e : Edge)
    (C : DegreeGateWordOffer→ℝ) (s : ℝ) (t : Offer) (l r : Edge)
    (hPair : degreeGateFirstChildren e t={l,r}) (hDistinct : l≠r)
    (m n : DegreeGateWordOffer) (hm : List.IsPrefix [(t,l)] m.1) (hn : List.IsPrefix [(t,l)] n.1)
    (hc0 : 0<C ([],t)) (hcS : C ([],t)≤s) :
    let K := degreeGateTwoMarkClock C m n
    let L := fun a b=>degreeGateTruth (degreeGateDirectSurvives T d l (some t)
      (K a b∘degreeGatePrependCandidate [(t,l)]) (C ([],t)))
    let R := degreeGateTruth (degreeGateDirectSurvives T d r (some t)
      (C∘degreeGatePrependCandidate [(t,r)]) (C ([],t)))
    degreeGateSecondBit (fun a b=>degreeGateTruth (degreeGateCandidateFailure T d e (K a b) s t)) =
      -R*degreeGateSecondBit L := by
  intro K L R
  have hM : ([],t)≠m := fun h=>by rw [←h] at hm; simp at hm
  have hN : ([],t)≠n := fun h=>by rw [←h] at hn; simp at hn
  have hClk (a b : Bool) : K a b ([],t)=C ([],t) := by simp [K,degreeGateTwoMarkClock,hM,hN]
  have hRight (a b : Bool) : degreeGateTruth (degreeGateDirectSurvives T d r (some t)
      (K a b∘degreeGatePrependCandidate [(t,r)]) (C ([],t)))=R := by
    unfold R
    apply congrArg degreeGateTruth
    apply propext
    apply degree_gate_direct_survives_congr
    intro q _
    have hf : List.IsPrefix [(t,r)] (degreeGatePrependCandidate [(t,r)] q).1 :=
      List.prefix_append _ _
    have hQ : degreeGatePrependCandidate [(t,r)] q≠m := by
      intro he
      exact degree_gate_two_distinct_suffixes t l r hDistinct m.1 ⟨hm,he ▸ hf⟩
    have hP : degreeGatePrependCandidate [(t,r)] q≠n := by
      intro he
      exact degree_gate_two_distinct_suffixes t l r hDistinct n.1 ⟨hn,he ▸ hf⟩
    simp [K,degreeGateTwoMarkClock,hQ,hP]
  have hEq (a b : Bool) :
      degreeGateTruth (degreeGateCandidateFailure T d e (K a b) s t)=1-L a b*R := by
    unfold degreeGateCandidateFailure
    rw [hClk,hPair,forall_mem_insert]
    simp only [mem_singleton,forall_eq,hc0.ne',false_or,hc0,hcS,true_and]
    rw [degree_gate_truth_not,degree_gate_truth_and,hRight]
  simp only [degreeGateSecondBit,hEq]
  ring

theorem degree_gate_candidate_terminal_mark (T : Finset Offer) (d : ℕ) (e : Edge)
    (C : DegreeGateWordOffer→ℝ) (s : ℝ) (t : Offer) (m : DegreeGateWordOffer)
    :
    let K := degreeGateTwoMarkClock C ([],t) m
    ∀ b,
      (degreeGateTruth (degreeGateCandidateFailure T d e (K true b) s t)-
        degreeGateTruth (degreeGateCandidateFailure T d e (K false b) s t)) =
      -degreeGateTruth (degreeGateCandidateFailure T d e (K false b) s t) := by
  intro K b
  have hClk : K true b ([],t)=0 := by simp [K,degreeGateTwoMarkClock]
  have hOff : degreeGateTruth (degreeGateCandidateFailure T d e (K true b) s t)=0 := by
    unfold degreeGateCandidateFailure
    simp [degreeGateTruth,hClk]
  rw [hOff,zero_sub]

theorem degree_gate_candidate_late_relay_zero (T : Finset Offer) (d : ℕ) (e : Edge)
    (C : DegreeGateWordOffer→ℝ) (s : ℝ) (t : Offer) (m n : DegreeGateWordOffer)
    (hm : ([],t)≠m) (hn : ([],t)≠n) (hLate : s<C ([],t)) :
    let K := degreeGateTwoMarkClock C m n
    degreeGateSecondBit (fun a b=>degreeGateTruth (degreeGateCandidateFailure T d e (K a b) s t))=0 := by
  intro K
  have hClk (a b : Bool) : K a b ([],t)=C ([],t) := by simp [K,degreeGateTwoMarkClock,hm,hn]
  have hEq (a b : Bool) : degreeGateTruth (degreeGateCandidateFailure T d e (K a b) s t)=
      degreeGateTruth (C ([],t)≠0) := by
    unfold degreeGateCandidateFailure
    simp only [hClk,(not_le_of_gt hLate),false_and,and_false,or_false]
  simp only [degreeGateSecondBit,hEq]
  ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
