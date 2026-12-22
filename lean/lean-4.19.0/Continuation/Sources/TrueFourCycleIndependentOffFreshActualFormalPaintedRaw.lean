module

public import TrueFourCycleIndependentOffFreshActualAnchorExhaustion
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

def offFreshPaintedFormalSteps (S : DegreeGateCoverChart) (L : List (Offer×Edge)) : DegreeGateWord :=
  L.map fun q=>(S.physical q.1,degreeGatePaintEdge S.φ q.2)

/-- The physical read of the canonical formal step list is exactly
the original native raw address, including every selected child. -/
theorem off_fresh_actual_formal_steps_paint_raw
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (e : Edge) (he : e∈S.graph) :
    offFreshPaintedFormalSteps S (offFreshActualFormalSteps S hs e he)=
      degreeGateResourceAddress S hs e he := by
  generalize hk : e.2=k
  induction k using Nat.strong_induction_on generalizing e with
  | ind k ih =>
    by_cases h : e=(0,1)
    · subst e
      rw [offFreshActualFormalSteps,dite_eq_left rfl,degree_gate_resource_address_root]
      rfl
    · let t := degreeGateBirthOf hs e he h
      have ht := degree_gate_birth_of_spec hs e he h
      let p := degreeGateBirthParent t
      have hp := degree_gate_tree_parent_decreases S e t ht.1 ht.2
      have hI := ih p.2 (hp.2.trans_le hk.le) p hp.1 rfl
      rw [offFreshActualFormalSteps,dite_eq_right h,degree_gate_resource_address_step S hs e he h]
      unfold offFreshPaintedFormalSteps at hI ⊢
      rw [List.map_append,hI]
      rfl

theorem off_fresh_actual_formal_drop_paint_raw
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S) (e : Edge) (he : e∈S.graph)
    (k : ℕ) :
    offFreshPaintedFormalSteps S ((offFreshActualFormalSteps S hs e he).drop k)=
      (degreeGateResourceAddress S hs e he).drop k := by
  change (((offFreshActualFormalSteps S hs e he).drop k).map
    (fun q=>(S.physical q.1,degreeGatePaintEdge S.φ q.2)))=_
  rw [List.map_drop]
  exact congrArg (List.drop k) (off_fresh_actual_formal_steps_paint_raw S hs e he)

#print axioms off_fresh_actual_formal_steps_paint_raw
#print axioms off_fresh_actual_formal_drop_paint_raw
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
