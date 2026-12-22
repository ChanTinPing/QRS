module

public import TrueFourCycleIndependentOffFreshAtlasBirthTopReadout
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- The support enumeration is not inferred from a same-size
approximation. Each top is paired, in original chronological order,
with the third label of the corresponding actual address step. -/
theorem off_fresh_actual_ancestry_painted_top_word
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (e : Edge) (he : e∈S.graph) :
    let O := degreeGatePaintEdge S.φ (0,1)
    let L := degreeGateAncestralBirths S hs e he
    let W := degreeGateResourceAddress S hs e he
    (L.map (fun t => S.φ t.c)) = (degreeGatePhysicalWordLabels O W).map Prod.fst := by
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
      change ((degreeGateAncestralBirths S hs p hp.1++[t]).map (fun t => S.φ t.c)) =
        (degreeGatePhysicalWordLabels (degreeGatePaintEdge S.φ (0,1))
          (degreeGateResourceAddress S hs p hp.1++[(S.physical t,degreeGatePaintEdge S.φ e)])).map Prod.fst
      rw [degree_gate_physical_word_labels_append,List.map_append,List.map_append]
      dsimp only at hRec
      rw [hRec]
      have hpNow := degree_gate_address_current S hs p hp.1
      rw [hpNow]
      simp only [List.map_cons,List.map_nil,degreeGatePhysicalWordLabels,degreeGatePhysicalWordLabel]
      rw [off_fresh_atlas_birth_top_readout S t ht.1]

#print axioms off_fresh_actual_ancestry_painted_top_word
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
