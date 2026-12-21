module

public import TrueFourCycleIndependentOffShortSoleAliasJoinedRimInjective
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- A step in the actual formal arm is the unique catalog birth
of its child, so reading its literal address appends exactly
the genuine physical type and exiting resource. -/
theorem off_short_actual_atlas_child_address (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (t : Offer) (ht : t∈C.roster) (f : Edge) (hf : f∈C.graph)
    (hF : degreeGateBirthChild t f) :
    degreeGateResourceAddress C hs f hf =
      (degreeGateOfferAddress C hs t ht).1++[(C.physical t,degreeGatePaintEdge C.φ f)] := by
  have hTop := degree_gate_child_top t f hF
  have hf0 : f≠(0,1) := by
    intro h
    simp only [h,Prod.snd] at hTop
    have h1 := t.ab
    have h2 := t.bc
    omega
  let b := degreeGateBirthOf hs f hf hf0
  have hb := degree_gate_birth_of_spec hs f hf hf0
  have htEq : t=b := (Classical.choose_spec (hs.unique_birth f hf hf0)).2 t ⟨ht,hF⟩
  subst t
  exact degree_gate_resource_address_step C hs f hf hf0

theorem off_short_actual_atlas_arm_address (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (s f : Edge) (W : List (Offer×Edge)) (hW : OffShortAtlasArm C s W f) :
    ∀ (hs₀ : s∈C.graph) (hf : f∈C.graph),
      degreeGateResourceAddress C hs f hf=
        degreeGateResourceAddress C hs s hs₀++offShortAtlasPaintArm C W := by
  induction hW with
  | empty => intro hs₀ hf; simp [offShortAtlasPaintArm]
  | step ht hChild hTail ih =>
    rename_i t g f W
    intro hp hf
    have hg : g∈C.graph := by
      rcases hChild with rfl|rfl
      · exact (C.live t ht).2.2
      · exact (C.live t ht).2.1
    rw [ih hg hf,off_short_actual_atlas_child_address C hs t ht g hg hChild]
    simp [offShortAtlasPaintArm,degreeGateOfferAddress,List.append_assoc]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
