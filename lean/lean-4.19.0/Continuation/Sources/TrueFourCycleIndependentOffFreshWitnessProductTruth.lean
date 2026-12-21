module

public import TrueFourCycleIndependentOffFreshActualNamedTimedConePayment
public import TrueFourCycleIndependentOffFreshNativeChartSigned
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- Expand an unchanged sibling call into its own literal first
failures, without dropping the parent omission or changing its depth. -/
theorem off_fresh_native_sibling_block
    (T : Finset Offer) (d : ℕ) (r : Edge) (t : Offer)
    (C : DegreeGateWordOffer→ℝ) (s : ℝ) :
    degreeGateTruth (degreeGateDirectSurvives T (d+1) r (some t) C s) =
      ∏ q∈degreeGateFirstOffers T r (some t),
        degreeGateTruth (degreeGateCandidateFailure T d r C s q) := by
  rw [degree_gate_root_factor_product]

/-- Indicator form of the finite cone product once its exact roster
is identified. Distinguishes the event identity from the separately
proved measure/product formula. -/
theorem off_fresh_native_cone_product_truth
    (T : Finset Offer) (d : ℕ) (e : Edge) (C : DegreeGateWordOffer→ℝ)
    (time : DegreeGateWordOffer→ℝ) (O : Finset DegreeGateWordOffer) :
    (∏ q∈O,degreeGateTruth (degreeGateFiniteConeFailure T d e C (time q) q)) =
      degreeGateTruth (∀ q∈O,degreeGateFiniteConeFailure T d e C (time q) q) := by
  classical
  induction O using Finset.induction_on with
  | empty => simp [degreeGateTruth]
  | insert q O hq ih =>
    rw [Finset.prod_insert hq,ih,Finset.forall_mem_insert,degree_gate_truth_and]

#print axioms off_fresh_native_sibling_block
#print axioms off_fresh_native_cone_product_truth
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
