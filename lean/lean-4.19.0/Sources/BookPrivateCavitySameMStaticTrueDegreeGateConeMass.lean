module

public import BookPrivateCavitySameMStaticTrueDegreeGateGlobalBranchMass
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess MeasureTheory Set
open scoped Classical ENNReal
noncomputable section

def degreeGateRestrictedTapeExtend {A : Type*} (g : A→DegreeGateWordOffer)
    (x : A→ℝ) : DegreeGateWordOffer→ℝ :=
  Function.extend g x (fun _=>0)

theorem degree_gate_restricted_tape_measurable {A : Type*} (g : A→DegreeGateWordOffer)
    (z : DegreeGateWordOffer) : Measurable (fun x=>degreeGateRestrictedTapeExtend g x z) := by
  by_cases hz : z∈Set.range g
  · have h : ∀ x,degreeGateRestrictedTapeExtend g x z=x (Classical.choose hz) := by
      intro x
      unfold degreeGateRestrictedTapeExtend Function.extend
      rw [dite_eq_left (show ∃ a,g a=z from hz)]
    simp_rw [h]
    exact measurable_pi_apply _
  · have h : ∀ x,degreeGateRestrictedTapeExtend g x z=0 := fun _=>Function.extend_apply' _ _ _ hz
    simp_rw [h]
    exact measurable_const

theorem degree_gate_cone_candidate_mass (T : Finset Offer) (d : ℕ) (e : Edge)
    (p : Option Offer) (μ : Offer→Measure ℝ) [∀ q,IsProbabilityMeasure (μ q)]
    (W : DegreeGateWord) (t : Offer) (hW : (W,t)∈degreeGateDirectRoster T d e p)
    (s : ℝ) :
    let K := degreeGateEdgeCatalog T
    let q := degreeGateWordEnd e W
    let j := d-W.length-1
    let A := {z : ↥(degreeGateDirectRoster T d e p) // DegreeGateClockCone (W,t) z.1}
    let c : A→DegreeGateWordOffer := fun z=>z.1.1
    (Measure.pi fun z : A=>μ (c z).2)
      {x | degreeGateFiniteConeFailure T d e (degreeGateRestrictedTapeExtend c x) s (W,t)} =
      1 - K.gatedBranchLaw μ j q t (K.gatedHit j q t s) := by
  intro K q j A c
  let g : A→↥(degreeGateDirectRoster T d e p) := Subtype.val
  have hg : Function.Injective g := Subtype.val_injective
  have hc : Function.Injective c := Subtype.val_injective.comp hg
  let E := {x | degreeGateFiniteConeFailure T d e (degreeGateRestrictedTapeExtend c x) s (W,t)}
  have hE : MeasurableSet E :=
    degree_gate_branch_measurable T j q _ _ t measurable_const
      (fun z=>degree_gate_restricted_tape_measurable c (degreeGatePrependCandidate W z))
  have hmp := degree_gate_subtape_preserving g hg (fun z=>μ z.1.2)
  change (Measure.pi fun z=>μ (g z).1.2) E = _
  rw [←hmp.measure_preimage hE.nullMeasurableSet,←degree_gate_actual_global_candidate_mass T d e p μ W t hW s]
  congr 1
  ext x
  apply degree_gate_finite_cone_failure_congr T d e p _ _ s (W,t) hW
  intro z hz hCone
  let i : A := ⟨⟨z,hz⟩,hCone⟩
  have hi : c i=z := rfl
  change degreeGateRestrictedTapeExtend c (fun a=>x (g a)) z = degreeGateDirectTapeExtend T d e p x z
  rw [←hi]
  rw [degreeGateRestrictedTapeExtend,hc.extend_apply]
  simp [degreeGateDirectTapeExtend,c,i,g,hz]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
