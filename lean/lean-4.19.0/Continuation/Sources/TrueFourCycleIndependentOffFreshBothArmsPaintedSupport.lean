module

public import TrueFourCycleIndependentOffFreshAncestryOrientedWord
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem off_fresh_birth_vertices_union (L R : Finset Offer) :
    degreeGateBirthVertices (L∪R)=degreeGateBirthVertices L∪degreeGateBirthVertices R := by
  ext x
  simp only [degreeGateBirthVertices,Finset.mem_insert,Finset.mem_union,Finset.mem_biUnion]
  aesop

private theorem off_fresh_image_tops_eq (S : DegreeGateCoverChart) (L : List Offer) :
    ((L.map Offer.c).toFinset.image S.φ) = (L.map (fun t=>S.φ t.c)).toFinset := by
  ext x
  simp only [Finset.mem_image,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨y,⟨o,ho,rfl⟩,rfl⟩
    exact ⟨o,ho,rfl⟩
  · rintro ⟨o,ho,rfl⟩
    exact ⟨o.c,⟨o,ho,rfl⟩,rfl⟩

/-- Exact painted enrolled support of two real marked resources.
The two lists retain the actual orientation and chronological order;
the finite union identifies just the physical label set. -/
theorem off_fresh_both_arms_painted_enrolled_support
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (T : Finset Offer) (hT : degreeGateTyped S T)
    (t u : Offer) (ht : t∈S.roster) (hu : u∈S.roster) :
    let e := degreeGateBirthParent t
    let f := degreeGateBirthParent u
    let V := degreeGateResourceAddress S hs e (S.live t ht).1
    let W := degreeGateResourceAddress S hs f (S.live u hu).1
    let L := degreeGateAncestralBirths S hs e (S.live t ht).1
    let R := degreeGateAncestralBirths S hs f (S.live u hu).1
    let O := (S.φ 0,S.φ 1)
    let U := degreeGateEdgeVertices (degreeGatePositiveSupport (L.toFinset∪R.toFinset))
    U.image S.φ = insert O.1 (insert O.2
      (((degreeGateOrientedWords O V).map Prod.fst).toFinset ∪
        ((degreeGateOrientedWords O W).map Prod.fst).toFinset)) := by
  intro e f V W L R O U
  have hU : U=degreeGateBirthVertices (L.toFinset∪R.toFinset) :=
    off_fresh_actual_enrolled_support_exact S hs t u ht hu
  have hL : degreeGateBirthVertices L.toFinset = insert 0 (insert 1 ((L.map Offer.c).toFinset)) :=
    off_fresh_actual_ancestor_vertices_tops S hs e (S.live t ht).1
  have hR : degreeGateBirthVertices R.toFinset = insert 0 (insert 1 ((R.map Offer.c).toFinset)) :=
    off_fresh_actual_ancestor_vertices_tops S hs f (S.live u hu).1
  have hV : L.map (fun o => S.φ o.c)=(degreeGateOrientedWords O V).map Prod.fst :=
    off_fresh_actual_ancestry_oriented_top_word S hs T hT e (S.live t ht).1
  have hW : R.map (fun o => S.φ o.c)=(degreeGateOrientedWords O W).map Prod.fst :=
    off_fresh_actual_ancestry_oriented_top_word S hs T hT f (S.live u hu).1
  rw [hU,off_fresh_birth_vertices_union,hL,hR,Finset.image_union]
  simp only [Finset.image_insert,off_fresh_image_tops_eq,hV,hW]
  ext x
  simp only [Finset.mem_insert,Finset.mem_union,O]
  tauto

#print axioms off_fresh_both_arms_painted_enrolled_support
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
