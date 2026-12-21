module

public import TrueFourCycleIndependentOffFreshActualNamedTimedConePayment
public import TrueFourCycleIndependentOffFreshWitnessProductTruth
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical ENNReal BigOperators
noncomputable section

/-- Exact integration of the native four-world identity. `hActual`
must be supplied by the literal roster/clock casebook, not by the
absolute bound on the coefficient. The measure in the conclusion
is the very product tape used for both named cone payments. -/
theorem off_fresh_signed_native_marked_coefficient_exact
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (τ : Offer) (a : ℝ≥0∞) [Fact (a≤1)] (s sign : ℝ)
    (m n : ↥(degreeGateDirectRoster T d e p))
    (W : Set (↥(degreeGateDirectRoster T d e p)→ℝ)) (hW : MeasurableSet W) :
    let U := degreeGateDirectRoster T d e p
    let A := (Finset.univ.filter fun q : ↥U=>q.1.2=τ).erase m |>.erase n
    let ν := Measure.pi (fun q : ↥U=>degreeGateMarkedClock τ a m.1 n.1 q.1)
    (∀ᵐ x ∂ν,degreeGateSecondBit (fun i j=>degreeGateTruth
      (degreeGateDirectSurvives T d e p
        (degreeGateTwoMarkClock (degreeGateDirectTapeExtend T d e p x) m.1 n.1 i j) s))
      =W.indicator (fun _=>sign) x) →
    degreeGateMean (degreeGateDelta m (degreeGateDelta n (degreeGateDirectPay T d e p s)))
      A.toList ∅ a.toReal = sign*(ν W).toReal := by
  intro U A ν hActual
  rw [degree_gate_direct_marked_coefficient_eq]
  change (∫ x,degreeGateSecondBit (fun i j=>degreeGateTruth
      (degreeGateDirectSurvives T d e p
        (degreeGateTwoMarkClock (degreeGateDirectTapeExtend T d e p x) m.1 n.1 i j) s)) ∂ν)=_
  rw [integral_congr_ae hActual,integral_indicator hW,integral_const,
    Measure.real,Measure.restrict_apply_univ,smul_eq_mul,mul_comm]

#print axioms off_fresh_signed_native_marked_coefficient_exact
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
