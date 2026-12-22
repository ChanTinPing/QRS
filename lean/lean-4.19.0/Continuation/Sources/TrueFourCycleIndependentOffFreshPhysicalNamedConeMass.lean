module

public import TrueFourCycleIndependentOffFreshPhysicalConeEquiv
public import TrueFourCycleIndependentOffFreshOccurrenceFubini
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical ENNReal BigOperators
noncomputable section

/-- The actual named candidate's coordinate block in the global
marked product has the ordinary no-hit probability, at any fixed
incoming horizon s (hence also after freezing positive spine clocks). -/
theorem off_fresh_physical_named_cone_mass
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (W : DegreeGateWord) (t : Offer) (hW : (W,t)∈degreeGateDirectRoster T d e p)
    (τ : Offer) (a : ℝ≥0∞) [Fact (a≤1)] (n : DegreeGateWordOffer)
    (hOut : ¬DegreeGateClockCone (W,t) n) (s : ℝ) :
    let K := degreeGateEdgeCatalog T
    let q := degreeGateWordEnd e W
    let j := d-W.length-1
    let A := {z : ↥(degreeGateDirectRoster T d e p) // DegreeGateClockCone (W,t) z.1}
    (Measure.pi fun z : A=>degreeGateMarkedClock τ a (W,t) n z.1.1)
      {x | degreeGateFiniteConeFailure T d e
        (degreeGateRestrictedTapeExtend (fun z : A=>z.1.1) x) s (W,t)} =
      1-K.gatedRegularHit (degreeGateFixedTypeClock τ a) j q t s := by
  intro K q j A
  let r := degreeGateWordLast p W
  have hs := (degree_gate_direct_roster_spec T d e p W t).mp hW
  have ht : t∈degreeGateFirstOffers T q r := mem_filter.mpr ⟨hs.2.2.1,hs.2.2.2⟩
  let b : K.privateOffers q r := ⟨t,(degree_gate_edge_catalog_first T q r).symm ▸ ht⟩
  let f := offFreshPhysicalConeEquiv T d e p W t hW
  let c : A→DegreeGateWordOffer := fun i=>i.1.1
  have hc : Function.Injective c := Subtype.val_injective.comp Subtype.val_injective
  have hf (i) : c (f i)=degreeGatePrependCandidate W
      (degreeGateCatalogAddress T (j+1) q r ⟨b,i⟩) := rfl
  have hRoot : c (f none)=(W,t) := by
    rw [hf]
    simp [degreeGateCatalogAddress, degreeGatePrependCandidate, b, id]
  apply off_fresh_named_cone_failure_mass K (degreeGateFixedTypeClock τ a) j q t s
    (fun i : A=>degreeGateMarkedClock τ a (W,t) n (c i)) f
  · intro i
    have hι := off_fresh_marked_terminal_cone_laws τ a (W,t) n hOut _ (f i).2
    rw [hι]
    rcases i with (_|i)
    · rw [ite_eq_left hRoot]
    · have hNe : c (f (some i))≠(W,t) := by
        intro h
        exact Option.some_ne_none i (f.injective (hc (h.trans hRoot.symm)))
      rw [ite_eq_right hNe]
      change degreeGateFixedTypeClock τ a (c (f (some i))).2 = _
      rw [hf]
      rcases i with i|i
      · exact congrArg (degreeGateFixedTypeClock τ a)
          (degree_gate_catalog_address_tag T j (K.left q t) (some t) i)
      · exact congrArg (degreeGateFixedTypeClock τ a)
          (degree_gate_catalog_address_tag T j (K.right q t) (some t) i)
  · exact degree_gate_branch_measurable T j q _ _ t measurable_const
      (fun z=>degree_gate_restricted_tape_measurable c (degreeGatePrependCandidate W z))
  · intro x
    let C := degreeGateRestrictedTapeExtend c
      (fun i=>offFreshNamedBranchFlatten K j q t x (f.symm i))
    change degreeGateCandidateFailure T j q (C∘degreeGatePrependCandidate W) s t ↔
      x∉K.gatedHit j q t s
    apply off_fresh_candidate_failure_named_branch T j q r _ s b x
    intro i
    change C (degreeGatePrependCandidate W (degreeGateCatalogAddress T (j+1) q r ⟨b,i⟩))=_
    rw [←hf]
    unfold C degreeGateRestrictedTapeExtend
    rw [hc.extend_apply,Equiv.symm_apply_apply]

#print axioms off_fresh_physical_named_cone_mass
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
