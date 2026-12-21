module

public import TrueFourCycleIndependentOffNativeMinimalDisjointForcedWords
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- An ordinary positive face in the union of two actual spines
already belongs to one of those spines. An edge from a left-only
label to a right-visible vertex therefore forces the latter
vertex to be visible on both spines, not another exclusive birth. -/
theorem off_native_no_ordinary_cross_suffix_edge
    (X Y : Finset Offer) (x y : ℕ)
    (hx : x∉degreeGateEdgeVertices (degreeGatePositiveSupport Y))
    (h : canonicalEdge x y∈degreeGatePositiveSupport (X∪Y)) :
    y∈degreeGateEdgeVertices (degreeGatePositiveSupport X) := by
  rw [degree_gate_union_positive_support] at h
  have hm (S : Finset Edge) (hS : canonicalEdge x y∈S) :
      x∈degreeGateEdgeVertices S ∧ y∈degreeGateEdgeVertices S := by
    rcases le_total x y with hxy|hyx
    · have ht : (x,y)∈S := by simpa [canonicalEdge,min_eq_left hxy,max_eq_right hxy] using hS
      exact ⟨mem_biUnion.mpr ⟨(x,y),ht,by simp⟩,mem_biUnion.mpr ⟨(x,y),ht,by simp⟩⟩
    · have ht : (y,x)∈S := by simpa [canonicalEdge,min_eq_right hyx,max_eq_left hyx] using hS
      exact ⟨mem_biUnion.mpr ⟨(y,x),ht,by simp⟩,mem_biUnion.mpr ⟨(y,x),ht,by simp⟩⟩
  rcases mem_union.mp h with hX|hY
  · exact (hm _ hX).2
  · exact False.elim (hx (hm _ hY).1)

/-- A new formal vertex in one positive path is enrolled by the
same birth wherever else it is visible. This transfers the
exclusive-suffix/old-by-fork distinction without using real labels. -/
theorem off_native_shared_positive_vertex_same_birth
    (C : DegreeGateCoverChart) (hUnique : degreeGateUniqueBirthTop C)
    (X Y : Finset Offer) (hX : X⊆C.roster) (hY : Y⊆C.roster) (hAnc : DegreeGateAncestral Y)
    (q : Offer) (hq : q∈X) (hy : q.c∈degreeGateEdgeVertices (degreeGatePositiveSupport Y)) :
    q∈Y := by
  rw [degree_gate_ancestral_vertices_eq _ hAnc] at hy
  simp only [mem_insert] at hy
  rcases hy with h|h|hy
  · have ha := q.ab; have hb := q.bc; omega
  · have ha := q.ab; have hb := q.bc; omega
  · obtain ⟨t,ht,he⟩ := mem_image.mp hy
    exact (hUnique t (hY ht) q (hX hq) he) ▸ ht

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
