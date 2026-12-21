module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedRootShared
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

def degreeGateOneMarkClock (C : DegreeGateWordOffer→ℝ) (m : DegreeGateWordOffer) (a : Bool) :=
  degreeGateTwoMarkClock C m m a false

def degreeGateSingleBit (f : Bool→ℝ) := f true-f false

theorem degree_gate_one_mark_clock_eq_off (C : DegreeGateWordOffer→ℝ) (m q : DegreeGateWordOffer) :
    degreeGateOneMarkClock C m false q=C q := by simp [degreeGateOneMarkClock,degreeGateTwoMarkClock]

theorem degree_gate_one_mark_clock_inactive (C : DegreeGateWordOffer→ℝ) (m q : DegreeGateWordOffer)
    (a : Bool) (h : q≠m) : degreeGateOneMarkClock C m a q=C q := by
  simp [degreeGateOneMarkClock,degreeGateTwoMarkClock,h]

theorem degree_gate_signed_single_root (T : Finset Offer) (d : ℕ) (e : Edge)
    (p : Option Offer) (C : DegreeGateWordOffer→ℝ) (s : ℝ) (t : Offer)
    (ht : t∈degreeGateFirstOffers T e p) (m : DegreeGateWordOffer) (hm : DegreeGateBelowCandidate e t m) :
    let R := degreeGateFirstOffers T e p
    let K := degreeGateOneMarkClock C m
    let A := ∏ q∈R.erase t,degreeGateTruth (degreeGateCandidateFailure T d e C s q)
    degreeGateSingleBit (fun a=>degreeGateTruth (degreeGateDirectSurvives T (d+1) e p (K a) s)) =
      A*degreeGateSingleBit (fun a=>degreeGateTruth (degreeGateCandidateFailure T d e (K a) s t)) := by
  intro R K A
  have hOther (a : Bool) (q : Offer) (hq : q∈R.erase t) :
      degreeGateTruth (degreeGateCandidateFailure T d e (K a) s q)=
        degreeGateTruth (degreeGateCandidateFailure T d e C s q) := by
    apply congrArg degreeGateTruth
    apply propext
    apply degree_gate_candidate_failure_congr
    intro z hz
    have hNe : q≠t := (mem_erase.mp hq).1
    have hM : z≠m := fun he=>degree_gate_first_branch_exclusive e q t hNe m ⟨he ▸ hz,hm⟩
    exact degree_gate_one_mark_clock_inactive C m z a hM
  have hEq (a : Bool) : degreeGateTruth (degreeGateDirectSurvives T (d+1) e p (K a) s)=
      A*degreeGateTruth (degreeGateCandidateFailure T d e (K a) s t) := by
    rw [degree_gate_root_factor_product]
    change (∏ q∈R,degreeGateTruth (degreeGateCandidateFailure T d e (K a) s q))=_
    rw [←Finset.prod_erase_mul R (fun q=>degreeGateTruth (degreeGateCandidateFailure T d e (K a) s q)) ht,
      Finset.prod_congr rfl (hOther a)]
  simp only [degreeGateSingleBit,hEq]
  ring

theorem degree_gate_signed_single_child (T : Finset Offer) (d : ℕ) (e : Edge)
    (C : DegreeGateWordOffer→ℝ) (s : ℝ) (t : Offer) (l r : Edge)
    (hPair : degreeGateFirstChildren e t={l,r}) (hDistinct : l≠r)
    (m : DegreeGateWordOffer) (hm : List.IsPrefix [(t,l)] m.1)
    (hc0 : 0<C ([],t)) (hcS : C ([],t)≤s) :
    let K := degreeGateOneMarkClock C m
    let L := fun a=>degreeGateTruth (degreeGateDirectSurvives T d l (some t)
      (K a∘degreeGatePrependCandidate [(t,l)]) (C ([],t)))
    let R := degreeGateTruth (degreeGateDirectSurvives T d r (some t)
      (C∘degreeGatePrependCandidate [(t,r)]) (C ([],t)))
    degreeGateSingleBit (fun a=>degreeGateTruth (degreeGateCandidateFailure T d e (K a) s t)) =
      -R*degreeGateSingleBit L := by
  intro K L R
  have hM : ([],t)≠m := fun h=>by rw [←h] at hm; simp at hm
  have hClk (a : Bool) : K a ([],t)=C ([],t) := degree_gate_one_mark_clock_inactive C m _ a hM
  have hRight (a : Bool) : degreeGateTruth (degreeGateDirectSurvives T d r (some t)
      (K a∘degreeGatePrependCandidate [(t,r)]) (C ([],t)))=R := by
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
    exact degree_gate_one_mark_clock_inactive C m _ a hQ
  have hEq (a : Bool) :
      degreeGateTruth (degreeGateCandidateFailure T d e (K a) s t)=1-L a*R := by
    unfold degreeGateCandidateFailure
    rw [hClk,hPair,forall_mem_insert]
    simp only [mem_singleton,forall_eq,hc0.ne',false_or,hc0,hcS,true_and]
    rw [degree_gate_truth_not,degree_gate_truth_and,hRight]
  simp only [degreeGateSingleBit,hEq]
  ring

theorem degree_gate_signed_single_terminal (T : Finset Offer) (d : ℕ) (e : Edge)
    (C : DegreeGateWordOffer→ℝ) (s : ℝ) (t : Offer) :
    degreeGateSingleBit (fun a=>degreeGateTruth (degreeGateCandidateFailure T d e
      (degreeGateOneMarkClock C ([],t) a) s t)) =
    -degreeGateTruth (degreeGateCandidateFailure T d e C s t) := by
  have hOn : degreeGateOneMarkClock C ([],t) true ([],t)=0 := by
    simp [degreeGateOneMarkClock,degreeGateTwoMarkClock]
  simp only [degreeGateSingleBit]
  have hOff : degreeGateOneMarkClock C ([],t) false=C := funext (degree_gate_one_mark_clock_eq_off C _)
  rw [hOff]
  have hFail := show ¬degreeGateCandidateFailure T d e (degreeGateOneMarkClock C ([],t) true) s t from by
    simp [degreeGateCandidateFailure,hOn]
  simp [degreeGateTruth,hFail]
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
