module

public import TrueFourCycleIndependentOffFreshWitnessIndicator
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical ENNReal BigOperators
noncomputable section

/-- Exact signed candidate coefficient in the actual formal clock
law, including both marked terminal cones jointly in one integral.
No stochastic comparison or rounded fatal mark payment is used. -/
theorem off_fresh_native_coefficient_paid_integral
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (τ : Offer) (a : ℝ≥0∞) [Fact (a≤1)] (s : ℝ)
    (m n : ↥(degreeGateDirectRoster T d e p))
    (hmn : ¬DegreeGateClockCone m.1 n.1) (hnm : ¬DegreeGateClockCone n.1 m.1) :
    let G := degreeGateDirectRoster T d e p
    let P := degreeGatePositiveSelected G m.1 n.1
    let O := offFreshCompleteConeRoster G e m.1 n.1
    let L (y : ↥P→ℝ) := degreeGateRestrictedTapeExtend
      (Subtype.val : ↥P→DegreeGateWordOffer) y
    let A := {y | DegreeGatePositiveSpine (L y) s m.1.1 ∧ DegreeGatePositiveSpine (L y) s n.1.1}
    let time (o : ↥O) (y : ↥P→ℝ) := degreeGateIncoming (L y) s o.1.1
    let hP : P⊆G := filter_subset _ _
    let g (q : ↥P) : ↥G := ⟨q.1,hP q.2⟩
    let μ (q : ↥G) := degreeGateMarkedClock τ a m.1 n.1 q.1
    let B (o : ↥O) := {q : ↥G // DegreeGateClockCone o.1 q.1}
    let F (o : ↥O) (y : ↥P→ℝ) :=
      (Measure.pi fun q : B o=>μ q.1)
        {z | degreeGateFiniteConeFailure T d e
          (degreeGateRestrictedTapeExtend (fun q : B o=>q.1.1) z) (time o y) o.1}
    let R (o : ↥O) (y : ↥P→ℝ) :=
      if o.1=m.1 ∨ o.1=n.1 then
        1-(degreeGateEdgeCatalog T).gatedRegularHit (degreeGateFixedTypeClock τ a)
          (d-o.1.1.length-1) (degreeGateWordEnd e o.1.1) o.1.2 (time o y)
      else F o y
    let Z := (Finset.univ.filter fun q : ↥G=>q.1.2=τ).erase m |>.erase n
    degreeGateMean (degreeGateDelta m (degreeGateDelta n (degreeGateDirectPay T d e p s)))
      Z.toList ∅ a.toReal =
      (-1:ℝ)^(offFreshNativeSignedExponent d m.1 n.1) *
        (∫⁻ y in A,∏ o,R o y ∂(Measure.pi fun q=>μ (g q))).toReal := by
  intro G P O L A time hP g μ B F R Z
  let W := offFreshNativeWitness T d e p s m.1 n.1
  let sign := (-1:ℝ)^(offFreshNativeSignedExponent d m.1 n.1)
  have hW := off_fresh_native_witness_measurable T d e p s m.1 n.1
  have hExact := off_fresh_signed_native_marked_coefficient_exact T d e p τ a s sign m n W hW
    (Filter.Eventually.of_forall (fun x=>off_fresh_native_four_world_indicator T d e p
      s m.1 n.1 m.2 n.2 hmn hnm x))
  have hMass : (Measure.pi μ) W =
      ∫⁻ y in A,∏ o,R o y ∂(Measure.pi fun q=>μ (g q)) :=
    off_fresh_actual_named_timed_witness_payment T d e p τ a s m.1 n.1 m.2 n.2 hmn hnm
  change _ = sign * _
  rw [hExact,hMass]

#print axioms off_fresh_native_coefficient_paid_integral
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
