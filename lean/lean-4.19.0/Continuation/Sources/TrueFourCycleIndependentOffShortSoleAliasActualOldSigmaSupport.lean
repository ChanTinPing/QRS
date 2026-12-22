module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldTopSupport
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- The common positive σ is an actual formal birth on the end
resource's path. A physical equality of types is not enough: use
the empty parent-address and its first literal offer in the cone. -/
theorem off_short_old_first_exit_full_support
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (s f f' : Edge) (hs₀ : s∈C.graph) (hf : f∈C.graph) (hf' : f'∈C.graph)
    (σ : Offer) (es : Edge) (A : DegreeGateWord)
    (hS : degreeGateResourceAddress C hs s hs₀=[(σ,es)])
    (hF : degreeGateResourceAddress C hs f hf=(σ,es)::A) :
    ∃ (t : Offer) (ht : t∈C.roster), t∈degreeGateAncestralBirths C hs f hf ∧
      degreeGateBirthChild t s ∧ C.physical t=σ ∧ degreeGateOfferAddress C hs t ht=([],σ) ∧
      ∀ j∈({t.a,t.b,t.c}:Finset ℕ),
        j∈degreeGateEdgeVertices (degreeGatePositiveSupport
          ((degreeGateAncestralBirths C hs f hf).toFinset∪
           (degreeGateAncestralBirths C hs f' hf').toFinset)) := by
  have hNot : s≠(0,1) := by
    intro h
    subst s
    rw [degree_gate_resource_address_root] at hS
    cases hS
  let t := degreeGateBirthOf hs s hs₀ hNot
  have ht := degree_gate_birth_of_spec hs s hs₀ hNot
  let p := degreeGateBirthParent t
  have hp := (degree_gate_tree_parent_decreases C s t ht.1 ht.2).1
  have hStep : degreeGateResourceAddress C hs p hp++[(C.physical t,degreeGatePaintEdge C.φ s)]=[(σ,es)] :=
    (degree_gate_resource_address_step C hs s hs₀ hNot).symm.trans hS
  have hLast : (C.physical t,degreeGatePaintEdge C.φ s)=(σ,es) := by
    simpa using congrArg List.getLast? hStep
  have hNil : degreeGateResourceAddress C hs p hp=[] := by
    rw [hLast] at hStep
    exact List.append_cancel_right (show _++[(σ,es)]=[]++[(σ,es)] from hStep)
  have hType : C.physical t=σ := congrArg Prod.fst hLast
  have hAddr : degreeGateOfferAddress C hs t ht.1=([],σ) := Prod.ext hNil hType
  have hCone : DegreeGateStrictCone (degreeGateOfferAddress C hs t ht.1)
      (degreeGateResourceAddress C hs f hf) := by
    rw [hAddr,hF]
    exact ⟨es,A,rfl⟩
  obtain ⟨i,hi⟩ := (degree_gate_ancestor_at_all _ _).mp hCone
  let X := degreeGateAncestralBirths C hs f hf
  have hLen := degree_gate_chart_word_length C hs (C.roster.image C.physical)
    (fun t h=>mem_image_of_mem _ h) f hf
  have hiX : i.val<X.length := hLen ▸ i.isLt
  have hCX := degree_gate_chart_ancestor_index C hs f hf ⟨i.val,hiX⟩
  have hBirth : X[i.val]∈X := List.getElem_mem hiX
  have hRoster := (degree_gate_ancestral_births_geom C hs f hf).1
    (List.mem_toFinset.mpr hBirth)
  have hEq : X[i.val]=t := degree_gate_candidate_code_inj C hs hRoster ht.1
    (hCX.trans (hi.trans (by unfold degreeGateCandidateCode; rw [dite_eq_left ht.1])))
  have hT : t∈X := hEq ▸ hBirth
  refine ⟨t,ht.1,hT,ht.2,hType,hAddr,?_⟩
  intro j hj
  rw [degree_gate_positive_support_vertices_mem]
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  exact Or.inr (Or.inr ⟨t,Finset.mem_union_left _ (List.mem_toFinset.mpr hT),hj⟩)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
