module

public import TrueFourCycleIndependentOffFreshActualTimedConePayment
public import TrueFourCycleIndependentOffFreshPhysicalNamedConeMass
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical ENNReal BigOperators
noncomputable section

/-- Same tape and literal full-scan incoming horizons on the left;
selected-spine conditional product on the right. Both named terminal
cones occur in O with their own raw root clocks. -/
theorem off_fresh_actual_named_timed_witness_payment
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (τ : Offer) (a : ℝ≥0∞) [Fact (a≤1)] (s : ℝ) (m n : DegreeGateWordOffer)
    (hm : m∈degreeGateDirectRoster T d e p) (hn : n∈degreeGateDirectRoster T d e p)
    (hmn : ¬DegreeGateClockCone m n) (hnm : ¬DegreeGateClockCone n m) :
    let G := degreeGateDirectRoster T d e p
    let P := degreeGatePositiveSelected G m n
    let O := offFreshCompleteConeRoster G e m n
    let L (y : ↥P→ℝ) := degreeGateRestrictedTapeExtend
      (Subtype.val : ↥P→DegreeGateWordOffer) y
    let A := {y | DegreeGatePositiveSpine (L y) s m.1 ∧ DegreeGatePositiveSpine (L y) s n.1}
    let time (o : ↥O) (y : ↥P→ℝ) := degreeGateIncoming (L y) s o.1.1
    let hP : P⊆G := filter_subset _ _
    let g (q : ↥P) : ↥G := ⟨q.1,hP q.2⟩
    let μ (q : ↥G) := degreeGateMarkedClock τ a m n q.1
    let B (o : ↥O) := {q : ↥G // DegreeGateClockCone o.1 q.1}
    let F (o : ↥O) (y : ↥P→ℝ) :=
      (Measure.pi fun q : B o=>μ q.1)
        {z | degreeGateFiniteConeFailure T d e
          (degreeGateRestrictedTapeExtend (fun q : B o=>q.1.1) z) (time o y) o.1}
    let R (o : ↥O) (y : ↥P→ℝ) :=
      if o.1=m ∨ o.1=n then
        1-(degreeGateEdgeCatalog T).gatedRegularHit (degreeGateFixedTypeClock τ a)
          (d-o.1.1.length-1) (degreeGateWordEnd e o.1.1) o.1.2 (time o y)
      else F o y
    let C (x : ↥G→ℝ) := degreeGateDirectTapeExtend T d e p x
    (Measure.pi μ)
      {x | DegreeGatePositiveSpine (C x) s m.1 ∧ DegreeGatePositiveSpine (C x) s n.1 ∧
        ∀ o : ↥O,degreeGateFiniteConeFailure T d e (C x)
          (degreeGateIncoming (C x) s o.1.1) o.1} =
      ∫⁻ y in A,∏ o,R o y ∂(Measure.pi fun q=>μ (g q)) := by
  intro G P O L A time hP g μ B F R C
  rw [off_fresh_actual_full_timed_witness_payment T d e p τ a s m n hm hn hmn hnm]
  apply lintegral_congr
  intro y
  apply Finset.prod_congr rfl
  intro o _
  change F o y = R o y
  by_cases h : o.1=m ∨ o.1=n
  · unfold R
    rw [ite_eq_left h]
    rcases h with h|h
    · have heq : degreeGateMarkedClock τ a (o.1.1,o.1.2) n =
          degreeGateMarkedClock τ a m n := by rw [Prod.eta, h]
      have hM := off_fresh_physical_named_cone_mass T d e p o.1.1 o.1.2
        (by simpa only [Prod.eta,h] using hm) τ a n
        (by simpa only [Prod.eta,h] using hmn) (time o y)
      simp_rw [heq] at hM
      exact hM
    · have heq : degreeGateMarkedClock τ a (o.1.1,o.1.2) m =
          degreeGateMarkedClock τ a m n := by
        rw [Prod.eta, h]
        funext z
        unfold degreeGateMarkedClock degreeGateMarkWeight
        simp only [or_comm]
      have hN := off_fresh_physical_named_cone_mass T d e p o.1.1 o.1.2
        (by simpa only [Prod.eta,h] using hn) τ a m
        (by simpa only [Prod.eta,h] using hnm) (time o y)
      simp_rw [heq] at hN
      exact hN
  · exact (show R o y = F o y from ite_eq_right h).symm

#print axioms off_fresh_actual_named_timed_witness_payment
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
