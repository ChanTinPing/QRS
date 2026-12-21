module

public import TrueFourCycleIndependentOffFreshBirthVerticesInsert
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- Every actual ancestry list enrolls precisely the root endpoints
and its successive synthetic tops, despite the off-branch spoke
also being part of the positive support. -/
theorem off_fresh_actual_ancestor_vertices_tops
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (e : Edge) (he : e∈S.graph) :
    let L := degreeGateAncestralBirths S hs e he
    degreeGateBirthVertices L.toFinset = insert 0 (insert 1 ((L.map Offer.c).toFinset)) := by
  generalize hk : e.2=k
  induction k using Nat.strong_induction_on generalizing e with
  | h k ih =>
    by_cases h : e=(0,1)
    · subst e
      simp [degreeGateAncestralBirths,degreeGateBirthVertices]
    · let t := degreeGateBirthOf hs e he h
      have ht := degree_gate_birth_of_spec hs e he h
      let p := degreeGateBirthParent t
      have hp := degree_gate_tree_parent_decreases S e t ht.1 ht.2
      let L := degreeGateAncestralBirths S hs p hp.1
      have hRec : degreeGateBirthVertices L.toFinset =
          insert 0 (insert 1 ((L.map Offer.c).toFinset)) := ih p.2 (hp.2.trans_le hk.le) p hp.1 rfl
      have hP : p∈degreeGatePositiveSupport L.toFinset :=
        (degree_gate_ancestral_births_geom S hs p hp.1).2.2
      have hV := degree_gate_positive_vertices_subset_birth_vertices L.toFinset
      have ha : t.a∈degreeGateBirthVertices L.toFinset :=
        hV (Finset.mem_biUnion.mpr ⟨p,hP,by simp [p,degreeGateBirthParent]⟩)
      have hb : t.b∈degreeGateBirthVertices L.toFinset :=
        hV (Finset.mem_biUnion.mpr ⟨p,hP,by simp [p,degreeGateBirthParent]⟩)
      rw [degreeGateAncestralBirths,dif_neg h]
      change degreeGateBirthVertices (L++[t]).toFinset =
        insert 0 (insert 1 (((L++[t]).map Offer.c).toFinset))
      have hApp : (L++[t]).toFinset=insert t L.toFinset := by
        ext u
        simp [or_comm]
      rw [hApp,off_fresh_birth_vertices_insert _ _ ha hb,hRec]
      ext x
      simp [or_comm,or_left_comm,or_assoc]

#print axioms off_fresh_actual_ancestor_vertices_tops
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
