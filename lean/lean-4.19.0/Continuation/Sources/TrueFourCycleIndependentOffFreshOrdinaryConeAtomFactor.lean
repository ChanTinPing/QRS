module

public import TrueFourCycleIndependentOffFreshNativeCoefficientPaidIntegral
public import TrueFourCycleIndependentOffFreshRelativeClockDensity
public import BookPrivateCavitySameMStaticTrueDegreeGateMixedCalibratedWitness
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical ENNReal BigOperators
noncomputable section

/-- Split the ordinary physical off-cone into its atom availability
and regular survival. It is a multiplicative identity even at a=1,
not division by the probability of having selected a raw clock. -/
theorem off_fresh_ordinary_cone_atom_factor
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (m n o : DegreeGateWordOffer)
    (ho : o∈degreeGateMixedOff (degreeGateDirectRoster T d e p) e m n)
    (τ : Offer) (a : ℝ≥0∞) [Fact (a≤1)] (s : ℝ) :
    let K := degreeGateEdgeCatalog T
    let q := degreeGateWordEnd e o.1
    let j := d-o.1.length-1
    let A := {z : ↥(degreeGateDirectRoster T d e p) // DegreeGateClockCone o z.1}
    (Measure.pi fun z : A=>degreeGateMarkedClock τ a m n z.1.1)
      {x | degreeGateFiniteConeFailure T d e
        (degreeGateRestrictedTapeExtend (fun z : A=>z.1.1) x) s o} =
      (if o.2=τ then 1-a else 1) *
        (1-K.gatedRegularHit (degreeGateFixedTypeClock τ a) j q o.2 s) := by
  intro K q j A
  have hOrd : (fun z : A=>degreeGateMarkedClock τ a m n z.1.1) =
      (fun z : A=>degreeGateFixedTypeClock τ a z.1.1.2) := by
    funext z
    exact degree_gate_marked_clock_off_cone (degreeGateDirectRoster T d e p) e τ a m n o ho
      z.1.1 z.2
  rw [hOrd]
  have hO : o∈degreeGateDirectRoster T d e p := (mem_filter.mp ho).1
  have hEq := degree_gate_cone_candidate_mass T d e p (degreeGateFixedTypeClock τ a) o.1 o.2 hO s
  change _ = (if o.2=τ then 1-a else 1) * (1-K.gatedRegularHit _ j q o.2 s)
  rw [show (Measure.pi (fun z : A=>degreeGateFixedTypeClock τ a z.1.1.2))
    {x | degreeGateFiniteConeFailure T d e
      (degreeGateRestrictedTapeExtend (fun z : A=>z.1.1) x) s o} =
      1-K.gatedBranchLaw (degreeGateFixedTypeClock τ a) j q o.2
      (K.gatedHit j q o.2 s) from hEq]
  have h := degree_gate_gated_branch_regular_factor K τ a j q o.2 s
  change 1-K.gatedBranchLaw (degreeGateFixedTypeClock τ a) j q o.2
      (K.gatedHit j q o.2 s) =
    (1-(if o.2=τ then a else 0))*(1-K.gatedRegularHit (degreeGateFixedTypeClock τ a) j q o.2 s) at h
  rw [h]
  by_cases hA : o.2=τ <;> simp [hA]

#print axioms off_fresh_ordinary_cone_atom_factor
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
