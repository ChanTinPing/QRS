module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedRelayActual
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_root_shared_factor (T : Finset Offer) (d : ℕ) (e : Edge)
    (p : Option Offer) (C : DegreeGateWordOffer→ℝ) (s : ℝ)
    (t : Offer) (ht : t∈degreeGateFirstOffers T e p)
    (m n : DegreeGateWordOffer)
    (hm : DegreeGateBelowCandidate e t m) (hn : DegreeGateBelowCandidate e t n) :
    let R := degreeGateFirstOffers T e p
    let K := degreeGateTwoMarkClock C m n
    let A := ∏ q∈R.erase t,degreeGateTruth (degreeGateCandidateFailure T d e C s q)
    degreeGateSecondBit (fun a b=>degreeGateTruth (degreeGateDirectSurvives T (d+1) e p (K a b) s)) =
      A*degreeGateSecondBit (fun a b=>degreeGateTruth (degreeGateCandidateFailure T d e (K a b) s t)) := by
  intro R K A
  have hOther (a b : Bool) (q : Offer) (hq : q∈R.erase t) :
      degreeGateTruth (degreeGateCandidateFailure T d e (K a b) s q)=
        degreeGateTruth (degreeGateCandidateFailure T d e C s q) := by
    apply congrArg degreeGateTruth
    apply propext
    apply degree_gate_candidate_failure_congr
    intro z hz
    have hNe : q≠t := (mem_erase.mp hq).1
    have hM : z≠m := fun he=>degree_gate_first_branch_exclusive e q t hNe m ⟨he ▸ hz,hm⟩
    have hN : z≠n := fun he=>degree_gate_first_branch_exclusive e q t hNe n ⟨he ▸ hz,hn⟩
    simp [K,degreeGateTwoMarkClock,hM,hN]
  have hEq (a b : Bool) : degreeGateTruth (degreeGateDirectSurvives T (d+1) e p (K a b) s)=
      A*degreeGateTruth (degreeGateCandidateFailure T d e (K a b) s t) := by
    rw [degree_gate_root_factor_product]
    change (∏ q∈R,degreeGateTruth (degreeGateCandidateFailure T d e (K a b) s q))=_
    rw [←Finset.prod_erase_mul R (fun q=>degreeGateTruth (degreeGateCandidateFailure T d e (K a b) s q)) ht]
    rw [Finset.prod_congr rfl (hOther a b)]
  simp only [degreeGateSecondBit,hEq]
  ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
