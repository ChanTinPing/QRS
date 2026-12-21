module

public import TrueFourCycleIndependentOffFreshActualConeHorizons
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical ENNReal BigOperators
noncomputable section

/-- Same tape and literal full-scan incoming horizons on the left;
selected-spine conditional product on the right. Both named terminal
cones occur in O with their own raw root clocks. -/
theorem off_fresh_actual_full_timed_witness_payment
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
    let C (x : ↥G→ℝ) := degreeGateDirectTapeExtend T d e p x
    (Measure.pi μ)
      {x | DegreeGatePositiveSpine (C x) s m.1 ∧ DegreeGatePositiveSpine (C x) s n.1 ∧
        ∀ o : ↥O,degreeGateFiniteConeFailure T d e (C x)
          (degreeGateIncoming (C x) s o.1.1) o.1} =
      ∫⁻ y in A,∏ o,F o y ∂(Measure.pi fun q=>μ (g q)) := by
  intro G P O L A time hP g μ B F C
  have hSet : {x | DegreeGatePositiveSpine (C x) s m.1 ∧ DegreeGatePositiveSpine (C x) s n.1 ∧
          ∀ o : ↥O,degreeGateFiniteConeFailure T d e (C x)
            (degreeGateIncoming (C x) s o.1.1) o.1} =
      {x | (fun q=>x (g q))∈A ∧
          ∀ o : ↥O,degreeGateFiniteConeFailure T d e (C x) (time o (fun q=>x (g q))) o.1} := by
    ext x
    obtain ⟨hM,hN,hTime⟩ := off_fresh_full_positive_suffices_for_timings T d e p m n hm hn s x
    constructor
    · rintro ⟨hm',hn',hCone⟩
      refine ⟨⟨hM.mp hm',hN.mp hn'⟩,?_⟩
      intro o
      have hOne := hCone o
      rw [hTime o.1 o.2] at hOne
      exact hOne
    · rintro ⟨⟨hm',hn'⟩,hCone⟩
      refine ⟨hM.mpr hm',hN.mpr hn',?_⟩
      intro o
      rw [hTime o.1 o.2]
      exact hCone o
  rw [hSet]
  exact off_fresh_actual_two_spine_witness_fubini T d e p τ a s m n hm hn hmn hnm

#print axioms off_fresh_actual_full_timed_witness_payment
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
