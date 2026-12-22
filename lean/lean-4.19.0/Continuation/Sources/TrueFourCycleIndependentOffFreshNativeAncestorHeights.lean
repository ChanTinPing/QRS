module

public import TrueFourCycleIndependentOffFreshRealAtlasDistinctCopies
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- Formal ancestors are listed in exact raw prefix-height order.
This is needed to split the trunk list (not merely its underlying
set), including the last common birth with two different spokes. -/
theorem off_fresh_actual_ancestor_heights
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (e : Edge) (he : e∈S.graph) :
    let L := degreeGateAncestralBirths S hs e he
    let W := degreeGateResourceAddress S hs e he
    L.map (fun t => (degreeGateCandidateCode S hs t).1.length)=List.range W.length := by
  generalize hk : e.2=k
  induction k using Nat.strong_induction_on generalizing e with
  | ind k ih =>
    by_cases h : e=(0,1)
    · subst e
      rw [degreeGateAncestralBirths,dite_eq_left rfl,degree_gate_resource_address_root]
      rfl
    · let t := degreeGateBirthOf hs e he h
      have ht := degree_gate_birth_of_spec hs e he h
      let p := degreeGateBirthParent t
      have hp := degree_gate_tree_parent_decreases S e t ht.1 ht.2
      have hRec := ih p.2 (hp.2.trans_le hk.le) p hp.1 rfl
      rw [degreeGateAncestralBirths,dite_eq_right h,degree_gate_resource_address_step S hs e he h]
      dsimp only at hRec
      simp only [List.map_append,List.length_append,List.length_singleton,List.map_cons,List.map_nil]
      rw [hRec,List.range_succ]
      have hA : degreeGateCandidateCode S hs t =
          (degreeGateResourceAddress S hs p hp.1,S.physical t) := by
        rw [degreeGateCandidateCode,dite_eq_left ht.1]
        rfl
      rw [hA]

theorem off_fresh_actual_ancestor_length_eq_word
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S) (e : Edge) (he : e∈S.graph) :
    (degreeGateAncestralBirths S hs e he).length=(degreeGateResourceAddress S hs e he).length := by
  have H := congrArg List.length (off_fresh_actual_ancestor_heights S hs e he)
  simpa only [List.length_map,List.length_range] using H

#print axioms off_fresh_actual_ancestor_heights
#print axioms off_fresh_actual_ancestor_length_eq_word
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
