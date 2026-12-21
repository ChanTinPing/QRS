module

public import TrueFourCycleIndependentOffFreshEnrolledEndpointsAncestry
public import TrueFourCycleIndependentOffFreshSolePairConverse
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

def degreeGateBirthVertices (X : Finset Offer) : Finset ℕ :=
  insert 0 (insert 1 (X.biUnion (fun o => {o.a,o.b,o.c})))

/-- No other positive labels besides endpoints of the root or named
ancestral births. In particular, a terminal cone is not included
merely because it will be paid in the same clock integral. -/
theorem degree_gate_positive_vertices_subset_birth_vertices (X : Finset Offer) :
    degreeGateEdgeVertices (degreeGatePositiveSupport X) ⊆ degreeGateBirthVertices X := by
  intro x hx
  obtain ⟨e,he,hxe⟩ := Finset.mem_biUnion.mp hx
  rcases Finset.mem_insert.mp he with rfl | he
  · change x∈({0,1}:Finset ℕ) at hxe
    rcases Finset.mem_insert.mp hxe with rfl|hxe
    · exact Finset.mem_insert_self _ _
    · obtain rfl := Finset.mem_singleton.mp hxe
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · obtain ⟨o,ho,heo⟩ := Finset.mem_biUnion.mp he
    have hEnd : x∈({o.a,o.b,o.c}:Finset ℕ) := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at heo hxe ⊢
      rcases heo with rfl|rfl <;> aesop
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨o,ho,hEnd⟩))

/-- Exact enrolled support of both marked resource addresses in the
same atlas, not a superset manufactured using the paid leaves. -/
theorem off_fresh_actual_enrolled_support_exact
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (t u : Offer) (ht : t∈S.roster) (hu : u∈S.roster) :
    let L := degreeGateAncestralBirths S hs (degreeGateBirthParent t) (S.live t ht).1
    let R := degreeGateAncestralBirths S hs (degreeGateBirthParent u) (S.live u hu).1
    let X := L.toFinset∪R.toFinset
    degreeGateEdgeVertices (degreeGatePositiveSupport X) = degreeGateBirthVertices X := by
  intro L R X
  let U := degreeGateEdgeVertices (degreeGatePositiveSupport X)
  obtain ⟨h0,h1,hL,hR⟩ := off_fresh_enrolled_endpoints_from_ancestry S hs t u ht hu
  apply Finset.Subset.antisymm (degree_gate_positive_vertices_subset_birth_vertices X)
  intro x hx
  change x∈insert 0 (insert 1 (X.biUnion (fun o : Offer => {o.a,o.b,o.c}))) at hx
  rcases Finset.mem_insert.mp hx with rfl|hx
  · exact h0
  rcases Finset.mem_insert.mp hx with rfl|hx
  · exact h1
  obtain ⟨o,ho,hxo⟩ := Finset.mem_biUnion.mp hx
  have hO : o.a∈U ∧ o.b∈U ∧ o.c∈U := by
    rcases Finset.mem_union.mp ho with ho|ho
    · exact hL o (List.mem_toFinset.mp ho)
    · exact hR o (List.mem_toFinset.mp ho)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hxo
  rcases hxo with rfl|rfl|rfl
  · exact hO.1
  · exact hO.2.1
  · exact hO.2.2

#print axioms off_fresh_actual_enrolled_support_exact
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
