module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedTreeLocality
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

def degreeGateTwoMarkClock (C : DegreeGateWordOffer→ℝ)
    (m n : DegreeGateWordOffer) (a b : Bool) (q : DegreeGateWordOffer) : ℝ :=
  if (q=m∧a=true) ∨ (q=n∧b=true) then 0 else C q

/-- Two marked clocks under distinct initial factors have no
four-world interaction outside those two exact branches. -/
theorem degree_gate_native_fork_difference (T : Finset Offer) (d : ℕ) (e : Edge)
    (p : Option Offer) (C : DegreeGateWordOffer→ℝ) (s : ℝ)
    (t u : Offer) (hte : t∈degreeGateFirstOffers T e p) (hue : u∈degreeGateFirstOffers T e p)
    (htu : t≠u) (m n : DegreeGateWordOffer)
    (hm : DegreeGateBelowCandidate e t m) (hn : DegreeGateBelowCandidate e u n) :
    let R := degreeGateFirstOffers T e p
    let K := degreeGateTwoMarkClock C m n
    let A := ∏ q∈(R.erase t).erase u, degreeGateTruth (degreeGateCandidateFailure T d e C s q)
    let L := fun a=>degreeGateTruth (degreeGateCandidateFailure T d e (K a false) s t)
    let D := fun b=>degreeGateTruth (degreeGateCandidateFailure T d e (K false b) s u)
    degreeGateSecondBit (fun a b=>degreeGateTruth (degreeGateDirectSurvives T (d+1) e p (K a b) s)) =
      A * (L true-L false) * (D true-D false) := by
  intro R K A L D
  have hT (a b : Bool) : degreeGateTruth (degreeGateCandidateFailure T d e (K a b) s t)=L a := by
    unfold L
    apply congrArg degreeGateTruth
    apply propext
    apply degree_gate_candidate_failure_congr
    intro q hq
    have hQ : q≠n := by
      intro h
      subst q
      exact degree_gate_first_branch_exclusive e t u htu n ⟨hq,hn⟩
    simp [K,degreeGateTwoMarkClock,hQ]
  have hU (a b : Bool) : degreeGateTruth (degreeGateCandidateFailure T d e (K a b) s u)=D b := by
    unfold D
    apply congrArg degreeGateTruth
    apply propext
    apply degree_gate_candidate_failure_congr
    intro q hq
    have hQ : q≠m := by
      intro h
      subst q
      exact degree_gate_first_branch_exclusive e t u htu m ⟨hm,hq⟩
    simp [K,degreeGateTwoMarkClock,hQ]
  have hOther (a b : Bool) (q : Offer) (hq : q∈(R.erase t).erase u) :
      degreeGateTruth (degreeGateCandidateFailure T d e (K a b) s q)=
        degreeGateTruth (degreeGateCandidateFailure T d e C s q) := by
    apply congrArg degreeGateTruth
    apply propext
    apply degree_gate_candidate_failure_congr
    intro z hz
    have h1 : q≠u := (mem_erase.mp hq).1
    have h2 : q≠t := (mem_erase.mp (mem_of_mem_erase hq)).1
    have hM : z≠m := fun he=>degree_gate_first_branch_exclusive e q t h2 m ⟨he ▸ hz,hm⟩
    have hN : z≠n := fun he=>degree_gate_first_branch_exclusive e q u h1 n ⟨he ▸ hz,hn⟩
    simp [K,degreeGateTwoMarkClock,hM,hN]
  have hUU : u∈R.erase t := mem_erase.mpr ⟨htu.symm,hue⟩
  have hEq (a b : Bool) : degreeGateTruth (degreeGateDirectSurvives T (d+1) e p (K a b) s)=
      A*L a*D b := by
    rw [degree_gate_root_factor_product]
    change (∏ t∈R, degreeGateTruth (degreeGateCandidateFailure T d e (K a b) s t))=_
    have hMain := Finset.prod_erase_mul R (fun q=>degreeGateTruth (degreeGateCandidateFailure T d e (K a b) s q)) hte
    have hNext := Finset.prod_erase_mul (R.erase t)
      (fun q=>degreeGateTruth (degreeGateCandidateFailure T d e (K a b) s q)) hUU
    rw [←hMain,←hNext]
    dsimp only
    rw [hT,hU]
    rw [Finset.prod_congr rfl (hOther a b)]
    unfold A
    ring
  simp only [degreeGateSecondBit,hEq]
  ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
