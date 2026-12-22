module

public import TrueFourCycleEffectiveSignedResourceProxyNativeSimpleBound
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset Set MeasureTheory
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 1500000 in
/-- Positive two-step pin charge for a time-marked path word. Candidate
weights are allowed to depend on the *whole* word and both time arms,
provided each word is bounded by the same positive template factor.
Only the labelled simple subset is summed; no cancellation assumption. -/
theorem effective_proxy_accepted_weighted_roster
    {n r i k : ℕ} {a : ℝ} {g : Graph}
    (hn : 12≤n) (hLate : JSP960.BookSingleSurvival.IntegerCut.actualCut (1/7) n ≤ i)
    (hg : degreeGateStrongPrefix n r a i g) (center : GraphVertex g)
    (u v : effectivePhysicalSpoke g center)
    (ok : (Fin k→effectivePhysicalSpoke g center)→effectivePhysicalSpoke g center→Prop)
    (hOk : ∀ xs y,ok xs y→effectiveWalkTarget u xs≠v)
    {K : ℝ} (hK : 0≤K) :
    let D := sharedBFLD n i
    let ζ := nativeDegreeMovingStripe n i
    let A := effectivePhysicalLink g center D
    ∀ mass : ((Fin k→effectivePhysicalSpoke g center)×effectivePhysicalSpoke g center)→ℝ,
      (∀ p,ok p.1 p.2→
        |mass p|≤K*((∏ j : Fin k,effectiveWalkStep (fun _=>A) u p.1 j 0)*
           A (effectiveWalkTarget u p.1) p.2*A p.2 v)) →
      (∑ p : (Fin k→effectivePhysicalSpoke g center)×effectivePhysicalSpoke g center,if ok p.1 p.2 then |mass p| else 0)≤K*(1+ζ)^k*((r:ℝ)/D^2) := by
  intro D ζ A f hf
  have hU := effective_proxy_accepted_simple_roster_bound hn hLate hg center u v ok hOk
  calc
    _ ≤ ∑ p : (Fin k→effectivePhysicalSpoke g center)×effectivePhysicalSpoke g center,K*(if ok p.1 p.2 then
          (∏ j : Fin k,effectiveWalkStep (fun _=>A) u p.1 j 0)*
            A (effectiveWalkTarget u p.1) p.2*A p.2 v else 0) := by
      apply Finset.sum_le_sum
      intro p _
      by_cases H : ok p.1 p.2
      · simpa only [H,ite_true] using hf p H
      · simp [H]
    _ = K*(∑ p : (Fin k→effectivePhysicalSpoke g center)×effectivePhysicalSpoke g center,if ok p.1 p.2 then
          (∏ j : Fin k,effectiveWalkStep (fun _=>A) u p.1 j 0)*
            A (effectiveWalkTarget u p.1) p.2*A p.2 v else 0) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left hU hK).trans_eq (by ring)

#print axioms effective_proxy_accepted_weighted_roster
end
end JSP960.TrueFourCycle

