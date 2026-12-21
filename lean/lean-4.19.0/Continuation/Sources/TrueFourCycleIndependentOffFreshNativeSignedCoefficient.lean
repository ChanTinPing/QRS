module

public import BookPrivateCavitySameMStaticTrueDegreeGateDirectCoefficient
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedRelayActual
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped BigOperators ENNReal Classical
noncomputable section

/-- Fresh selected positives are ordinary continuous clocks. The named
end marks also have continuous clocks independently of the raw mix a.
There is no division by 1-a, so the endpoint a=1 is not excluded. -/
theorem off_fresh_selected_clock_is_raw (τ : Offer) (a : ℝ≥0∞)
    (m n q : DegreeGateWordOffer) (h : q=m ∨ q=n ∨ q.2≠τ) :
    degreeGateMarkedClock τ a m n q=clockMeasure := by
  rcases h with rfl|rfl|h
  · simp [degreeGateMarkedClock,degreeGateMarkWeight,degreeGateZeroClock]
  · simp [degreeGateMarkedClock,degreeGateMarkWeight,degreeGateZeroClock]
  · by_cases hm : q=m <;> by_cases hn : q=n <;>
      simp [degreeGateMarkedClock,degreeGateMarkWeight,degreeGateZeroClock,hm,hn,h]

/-- Exact actual native finite difference conditional on the pointwise
signed relay identity for a measurable fresh witness. Nothing of a
signed nature is inferred from the absolute coefficient bound. -/
theorem off_fresh_signed_native_marked_coefficient
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (τ : Offer) (a : ℝ≥0∞) [Fact (a≤1)] (s sign B η : ℝ)
    (m n : ↥(degreeGateDirectRoster T d e p))
    (W : Set (↥(degreeGateDirectRoster T d e p)→ℝ)) (hW : MeasurableSet W)
    (hSign : |sign|=1) :
    let U := degreeGateDirectRoster T d e p
    let A := (Finset.univ.filter fun q : ↥U=>q.1.2=τ).erase m |>.erase n
    let ν := Measure.pi (fun q : ↥U=>degreeGateMarkedClock τ a m.1 n.1 q.1)
    (∀ᵐ x ∂ν,degreeGateSecondBit (fun i j=>degreeGateTruth
      (degreeGateDirectSurvives T d e p
        (degreeGateTwoMarkClock (degreeGateDirectTapeExtend T d e p x) m.1 n.1 i j) s))
      =W.indicator (fun _=>sign) x) →
    |(ν W).toReal-B|≤η*B →
    |degreeGateMean (degreeGateDelta m (degreeGateDelta n (degreeGateDirectPay T d e p s)))
      A.toList ∅ a.toReal-sign*B|≤η*B := by
  intro U A ν hActual hMass
  rw [degree_gate_direct_marked_coefficient_eq]
  change |(∫ x,degreeGateSecondBit (fun i j=>degreeGateTruth
      (degreeGateDirectSurvives T d e p
        (degreeGateTwoMarkClock (degreeGateDirectTapeExtend T d e p x) m.1 n.1 i j) s)) ∂ν)-sign*B|≤_
  rw [integral_congr_ae hActual,integral_indicator hW,integral_const,
    Measure.real,Measure.restrict_apply_univ,smul_eq_mul]
  rw [mul_comm ((ν W).toReal) sign,←mul_sub,abs_mul,hSign,one_mul]
  exact hMass

#print axioms off_fresh_selected_clock_is_raw
#print axioms off_fresh_signed_native_marked_coefficient
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
