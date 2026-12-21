module

public import TrueFourCycleIndependentOffShortSoleAliasCommonFormalBirth
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- Matching the empty actual parent word and σ identifies the
formal birth at a given first exit, even when the other arm chooses
the other child of that very same σ. -/
theorem off_short_actual_first_exit_top_of_root_mark
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (s : Edge) (hh : s∈C.graph) (σ : Offer) (es : Edge)
    (hS : degreeGateResourceAddress C hs s hh=[(σ,es)])
    (t : Offer) (ht : t∈C.roster)
    (hT : degreeGateOfferAddress C hs t ht=([],σ)) :
    t.c=s.2 := by
  have hNot : s≠(0,1) := by
    intro he
    subst s
    rw [degree_gate_resource_address_root] at hS
    cases hS
  let u := degreeGateBirthOf hs s hh hNot
  have hu := degree_gate_birth_of_spec hs s hh hNot
  let p := degreeGateBirthParent u
  have hp := (degree_gate_tree_parent_decreases C s u hu.1 hu.2).1
  have hStep : degreeGateResourceAddress C hs p hp++[(C.physical u,degreeGatePaintEdge C.φ s)]=[(σ,es)] :=
    (degree_gate_resource_address_step C hs s hh hNot).symm.trans hS
  have hLast : (C.physical u,degreeGatePaintEdge C.φ s)=(σ,es) := by
    simpa using congrArg List.getLast? hStep
  have hNil : degreeGateResourceAddress C hs p hp=[] := by
    rw [hLast] at hStep
    exact List.append_cancel_right (show _++[(σ,es)]=[]++[(σ,es)] from hStep)
  have hU : degreeGateOfferAddress C hs u hu.1=([],σ) := by
    exact Prod.ext hNil (congrArg Prod.fst hLast)
  have hEq := degree_gate_offer_address_injective C hs t u ht hu.1 (hT.trans hU.symm)
  exact (congrArg Offer.c hEq).trans (degree_gate_child_top u s hu.2).symm

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
