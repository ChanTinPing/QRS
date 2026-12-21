module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedRelayActual
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- Both marked formal coordinates lie below one actual first
candidate. All other same-call factors are literally unchanged in
all four worlds. This is the common-candidate counterpart of the
strict distinct-root fork identity. -/
theorem off_fresh_native_common_root_factor
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (C : DegreeGateWordOffer→ℝ) (s : ℝ) (t : Offer)
    (ht : t∈degreeGateFirstOffers T e p) (m n : DegreeGateWordOffer)
    (hm : DegreeGateBelowCandidate e t m) (hn : DegreeGateBelowCandidate e t n) :
    let K := degreeGateTwoMarkClock C m n
    let A := ∏ q∈(degreeGateFirstOffers T e p).erase t,
      degreeGateTruth (degreeGateCandidateFailure T d e C s q)
    degreeGateSecondBit (fun a b=>degreeGateTruth
      (degreeGateDirectSurvives T (d+1) e p (K a b) s)) =
    A*degreeGateSecondBit (fun a b=>degreeGateTruth
      (degreeGateCandidateFailure T d e (K a b) s t)) := by
  intro K A
  let R := degreeGateFirstOffers T e p
  have hOther (a b : Bool) (q : Offer) (hq : q∈R.erase t) :
      degreeGateTruth (degreeGateCandidateFailure T d e (K a b) s q) =
      degreeGateTruth (degreeGateCandidateFailure T d e C s q) := by
    have hqt : q≠t := (mem_erase.mp hq).1
    apply congrArg degreeGateTruth
    apply propext
    apply degree_gate_candidate_failure_congr
    intro z hz
    have hzm : z≠m := fun H=>degree_gate_first_branch_exclusive e q t hqt m ⟨H ▸ hz,hm⟩
    have hzn : z≠n := fun H=>degree_gate_first_branch_exclusive e q t hqt n ⟨H ▸ hz,hn⟩
    simp [K,degreeGateTwoMarkClock,hzm,hzn]
  have hAt (a b : Bool) :
      degreeGateTruth (degreeGateDirectSurvives T (d+1) e p (K a b) s)=
        A*degreeGateTruth (degreeGateCandidateFailure T d e (K a b) s t) := by
    rw [degree_gate_root_factor_product]
    change (∏ q∈R,degreeGateTruth (degreeGateCandidateFailure T d e (K a b) s q))=_
    have hEq := prod_erase_mul R
      (fun q=>degreeGateTruth (degreeGateCandidateFailure T d e (K a b) s q)) ht
    rw [←hEq,prod_congr rfl (hOther a b)]
  simp only [degreeGateSecondBit,hAt]
  ring

#print axioms off_fresh_native_common_root_factor
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
