module

public import TrueFourCycleIndependentOffFreshWitnessCleanFullValue
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

def offFreshNativeWitness
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (s : ℝ) (m n : DegreeGateWordOffer) :
    Set (↥(degreeGateDirectRoster T d e p)→ℝ) :=
  {x | let C := degreeGateDirectTapeExtend T d e p x
       DegreeGatePositiveSpine C s m.1 ∧ DegreeGatePositiveSpine C s n.1 ∧
       ∀ o : ↥(offFreshCompleteConeRoster (degreeGateDirectRoster T d e p) e m n),
         degreeGateFiniteConeFailure T d e C (degreeGateIncoming C s o.1.1) o.1}

theorem off_fresh_native_witness_measurable
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (s : ℝ) (m n : DegreeGateWordOffer) :
    MeasurableSet (offFreshNativeWitness T d e p s m n) := by
  let C := degreeGateDirectTapeExtend T d e p
  have hC (q : DegreeGateWordOffer) : Measurable (fun x=>C x q) :=
    degree_gate_measurable_direct_tape_extend T d e p q
  have hA := degree_gate_positive_spine_measurable C (fun _=>s) m.1 hC measurable_const
  have hB := degree_gate_positive_spine_measurable C (fun _=>s) n.1 hC measurable_const
  let O := offFreshCompleteConeRoster (degreeGateDirectRoster T d e p) e m n
  have hQ (o : ↥O) : MeasurableSet {x | degreeGateFiniteConeFailure T d e (C x)
      (degreeGateIncoming (C x) s o.1.1) o.1} :=
    degree_gate_branch_measurable T (d-o.1.1.length-1) (degreeGateWordEnd e o.1.1)
      _ _ o.1.2 (degree_gate_incoming_measurable C (fun _=>s) o.1.1 hC measurable_const)
      (fun z=>hC (degreeGatePrependCandidate o.1.1 z))
  have hAll : MeasurableSet {x | ∀ o : ↥O, degreeGateFiniteConeFailure T d e (C x)
      (degreeGateIncoming (C x) s o.1.1) o.1} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter hQ
  exact hA.inter (hB.inter hAll)

/-- Exact pointwise four-world identity under the original formal
clock scan. It requires only native roster membership and formal
incomparability, not an asymptotic estimate or a different clock tape. -/
theorem off_fresh_native_four_world_indicator
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (s : ℝ) (m n : DegreeGateWordOffer)
    (hm : m∈degreeGateDirectRoster T d e p) (hn : n∈degreeGateDirectRoster T d e p)
    (hmn : ¬DegreeGateClockCone m n) (hnm : ¬DegreeGateClockCone n m)
    (x : ↥(degreeGateDirectRoster T d e p)→ℝ) :
    offFreshNativeMixedBit T d e p (degreeGateDirectTapeExtend T d e p x) s m n =
      (offFreshNativeWitness T d e p s m n).indicator
        (fun _=>(-1:ℝ)^(offFreshNativeSignedExponent d m n)) x := by
  let C := degreeGateDirectTapeExtend T d e p x
  by_cases h : x∈offFreshNativeWitness T d e p s m n
  · rw [Set.indicator_of_mem h]
    obtain ⟨hM,hN,hO⟩ := h
    exact off_fresh_clean_full_witness_value T d e p C s m n hm hn hmn hnm hM hN
      (fun o ho=>hO ⟨o,ho⟩)
  · rw [Set.indicator_of_notMem h]
    by_contra hnz
    obtain ⟨hM,hN,hO⟩ := off_fresh_nonzero_implies_full_witness T d e p C s m n hm hn hmn hnm hnz
    exact h ⟨hM,hN,fun o=>hO o.1 o.2⟩

#print axioms off_fresh_native_four_world_indicator
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
