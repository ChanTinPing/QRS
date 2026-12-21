module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldArmFirstAddress
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- The two starts come from the *same* formal σ birth, by its
literal first parent-address, not by assuming that the two actual
exit edges agree. The equality of tops is available in both cases. -/
theorem off_short_old_actual_two_starts_one_birth
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (s t e f : Edge) (he : e∈C.graph) (hf : f∈C.graph)
    (W V : List (Offer×Edge)) (hW : OffShortAtlasArm C s W e)
    (hV : OffShortAtlasArm C t V f) (σ : Offer) (S T : Edge)
    (hL : degreeGateResourceAddress C hs e he=(σ,S)::offShortAtlasPaintArm C W)
    (hR : degreeGateResourceAddress C hs f hf=(σ,T)::offShortAtlasPaintArm C V) :
    ∃ (q : Offer) (_hq : q∈C.roster),
      degreeGateBirthChild q s ∧ degreeGateBirthChild q t ∧
      C.physical q=σ ∧ s.2=q.c ∧ t.2=q.c ∧
      ∀ j∈({q.a,q.b,q.c}:Finset ℕ),
        j∈degreeGateEdgeVertices (degreeGatePositiveSupport
          ((degreeGateAncestralBirths C hs e he).toFinset∪
           (degreeGateAncestralBirths C hs f hf).toFinset)) := by
  let S₀ := off_short_old_atlas_arm_start_mem C s e W hW he
  let T₀ := off_short_old_atlas_arm_start_mem C t f V hV hf
  have hS := off_short_old_atlas_arm_first_address C hs s e W hW he σ S hL
  have hT := off_short_old_atlas_arm_first_address C hs t f V hV hf σ T hR
  obtain ⟨q,hq,_,hqS,hσ,hqA,hSupport⟩ :=
    off_short_old_first_exit_full_support C hs s e f S₀ he hf σ S _ hS hL
  obtain ⟨p,hp,_,hpT,_,hpA,_⟩ :=
    off_short_old_first_exit_full_support C hs t f e T₀ hf he σ T _ hT hR
  have hEq := degree_gate_offer_address_injective C hs q p hq hp (hqA.trans hpA.symm)
  subst p
  exact ⟨q,hq,hqS,hpT,hσ,degree_gate_child_top q s hqS,degree_gate_child_top q t hpT,hSupport⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
