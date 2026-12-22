module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldJoinedCuts
public import TrueFourCycleIndependentOffShortDecodedActualChartData
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- Every selected post-σ birth is in the terminal resource's
literal ancestry. This is equality of formal offers via the
candidate address injection, not equality of physical types. -/
theorem off_short_old_atlas_step_mem_ancestry
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (s f : Edge) (W : List (Offer×Edge)) (hW : OffShortAtlasArm C s W f)
    (hs₀ : s∈C.graph) (hf : f∈C.graph) (τ : Offer) (g : Edge)
    (h : (τ,g)∈W) : τ∈degreeGateAncestralBirths C hs f hf := by
  obtain ⟨ht,hCone⟩ := off_short_actual_atlas_arm_step_cone C hs s f W hW
    hs₀ hf τ g h
  obtain ⟨i,hi⟩ := (degree_gate_ancestor_at_all _ _).mp hCone
  let X := degreeGateAncestralBirths C hs f hf
  have hLen := degree_gate_chart_word_length C hs (C.roster.image C.physical)
    (fun t h=>mem_image_of_mem _ h) f hf
  have hiX : i.val<X.length := hLen ▸ i.isLt
  have hCX := degree_gate_chart_ancestor_index C hs f hf ⟨i.val,hiX⟩
  have hBirth : X[i.val]∈X := List.getElem_mem hiX
  have hRoster := (degree_gate_ancestral_births_geom C hs f hf).1
    (List.mem_toFinset.mpr hBirth)
  have hEq : X[i.val]=τ := degree_gate_candidate_code_inj C hs hRoster ht
    (hCX.trans (hi.trans (by unfold degreeGateCandidateCode; rw [dite_eq_left ht])))
  exact hEq ▸ hBirth

/-- The rim support uses literal positive ancestry, not the
ambient set of all labels in the infinite formal atlas. -/
theorem off_short_old_actual_rim_top_mem_support
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (s f f' : Edge) (W : List (Offer×Edge)) (hW : OffShortAtlasArm C s W f)
    (hs₀ : s∈C.graph) (hf : f∈C.graph) (hf' : f'∈C.graph) :
    ∀ j∈W.map (fun z=>z.1.c),
      j∈degreeGateEdgeVertices (degreeGatePositiveSupport
        ((degreeGateAncestralBirths C hs f hf).toFinset∪
          (degreeGateAncestralBirths C hs f' hf').toFinset)) := by
  intro j hj
  obtain ⟨⟨τ,g⟩,hτ,rfl⟩ := List.mem_map.mp hj
  rw [degree_gate_positive_support_vertices_mem]
  exact Or.inr (Or.inr ⟨τ,Finset.mem_union_left _
    (List.mem_toFinset.mpr (off_short_old_atlas_step_mem_ancestry C hs s f W hW
      hs₀ hf τ g hτ)),Or.inr (Or.inr rfl)⟩)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
