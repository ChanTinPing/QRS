module

public import TrueFourCycleIndependentOffFreshActualConeRoster
public import BookPrivateCavitySameMStaticTrueDegreeGateSpineClock
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical ENNReal BigOperators
noncomputable section

/-- Canonical roster for the fresh literal two-mark chart. Use both
actual positive clock spines and the actual inherited horizon of each
terminal or ordinary off-cone. No separate disjointness hypotheses or
new ad hoc candidate sets are needed once the marks are incomparable. -/
theorem off_fresh_actual_two_spine_witness_fubini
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
    (Measure.pi μ)
      {x | (fun q=>x (g q))∈A ∧ ∀ o : ↥O,
        degreeGateFiniteConeFailure T d e (degreeGateDirectTapeExtend T d e p x)
          (time o (fun q=>x (g q))) o.1} =
      ∫⁻ y in A,∏ o,F o y ∂(Measure.pi fun q=>μ (g q)) := by
  intro G P O L A time hP g μ B F
  obtain ⟨hO,_,hDis,hAvoid⟩ := off_fresh_complete_cone_properties G e m n hm hn hmn hnm
  have hL (u : DegreeGateWordOffer) : Measurable (fun y=>L y u) :=
    degree_gate_restricted_tape_measurable (Subtype.val : ↥P→DegreeGateWordOffer) u
  have hA : MeasurableSet A :=
    (degree_gate_positive_spine_measurable L (fun _=>s) m.1 hL measurable_const).inter
      (degree_gate_positive_spine_measurable L (fun _=>s) n.1 hL measurable_const)
  have ht (o : ↥O) : Measurable (time o) :=
    degree_gate_incoming_measurable L (fun _=>s) o.1.1 hL measurable_const
  exact off_fresh_actual_marked_cones_fubini T d e p τ a m n P O hP hO hDis hAvoid
    A hA time ht

#print axioms off_fresh_actual_two_spine_witness_fubini
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
