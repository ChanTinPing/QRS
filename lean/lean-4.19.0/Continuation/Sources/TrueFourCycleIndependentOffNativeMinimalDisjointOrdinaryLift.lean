module

public import TrueFourCycleIndependentOffNativeMinimalDisjointSpokes
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- An old physical spoke on the injectively painted support really
is an ordinary formal edge. The old label is not inferred merely
from adjacency in the host. -/
theorem off_native_minimal_ordinary_spoke_lift
    (C : DegreeGateCoverChart) (X : Finset Offer) (hAnc : DegreeGateAncestral X)
    (q : Offer) (hq : q∈X) (x : ℕ) :
    let S := degreeGatePositiveSupport (degreeGatePriorBirths X q.c)
    let V := degreeGateEdgeVertices S
    x∈V → Set.InjOn C.φ ↑V →
    (canonicalEdge (C.φ q.a) (C.φ x)∈S.image (degreeGatePaintEdge C.φ) →
      canonicalEdge q.a x∈S) ∧
    (canonicalEdge (C.φ q.b) (C.φ x)∈S.image (degreeGatePaintEdge C.φ) →
      canonicalEdge q.b x∈S) := by
  intro S V hx hInj
  have hp : degreeGateBirthParent q∈S := degree_gate_prior_parent_mem X hAnc q hq
  have ha : q.a∈V := mem_biUnion.mpr ⟨degreeGateBirthParent q,hp,by simp [degreeGateBirthParent]⟩
  have hb : q.b∈V := mem_biUnion.mpr ⟨degreeGateBirthParent q,hp,by simp [degreeGateBirthParent]⟩
  have hOrd : ∀ e∈S,e.1<e.2 := by
    intro e he
    rcases mem_insert.mp he with rfl|he
    · norm_num
    · obtain ⟨t,_,ht⟩ := mem_biUnion.mp he
      simp only [degreeGateSpokes,mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl
      · exact t.ab.trans t.bc
      · exact t.bc
  constructor
  · exact degree_gate_paint_edge_lift S C.φ hInj hOrd q.a x ha hx
  · exact degree_gate_paint_edge_lift S C.φ hInj hOrd q.b x hb hx

/-- A formal ordinary edge with larger endpoint y (other than the
initial root edge) was born exactly when y was enrolled, attached
to the earlier endpoint x. This is the switch slot to retain when
forcing the arm. -/
theorem off_native_ordinary_edge_birth_at_larger
    (B : Finset Offer) (x y : ℕ) (hxy : x<y) (hy : 2≤y)
    (h : canonicalEdge x y∈degreeGatePositiveSupport B) :
    ∃ q∈B,q.c=y ∧ (q.a=x ∨ q.b=x) := by
  have h' : (x,y)∈degreeGatePositiveSupport B := by
    simpa [canonicalEdge,min_eq_left hxy.le,max_eq_right hxy.le] using h
  rcases mem_insert.mp h' with hRoot|hEdges
  · have he : y=1 := congrArg Prod.snd hRoot
    omega
  · obtain ⟨q,hq,hSpoke⟩ := mem_biUnion.mp hEdges
    simp only [degreeGateSpokes,mem_insert,mem_singleton] at hSpoke
    rcases hSpoke with hA|hB
    · exact ⟨q,hq,(congrArg Prod.snd hA).symm,Or.inl (congrArg Prod.fst hA).symm⟩
    · exact ⟨q,hq,(congrArg Prod.snd hB).symm,Or.inr (congrArg Prod.fst hB).symm⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
