module

public import TrueFourCycleIndependentOffFreshJoinedSupport
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- Adding a real positive birth to a parent-closed partial support
adds only the new top vertex. The two sibling spokes do not introduce
extra labels beyond the two already enrolled parent endpoints. -/
theorem off_fresh_birth_vertices_insert (X : Finset Offer) (o : Offer)
    (ha : o.a∈degreeGateBirthVertices X) (hb : o.b∈degreeGateBirthVertices X) :
    degreeGateBirthVertices (insert o X)=insert o.c (degreeGateBirthVertices X) := by
  ext x
  constructor
  · intro hx
    change x∈insert 0 (insert 1 ((insert o X).biUnion
      (fun u : Offer => {u.a,u.b,u.c}))) at hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨u,hu,hxu⟩ := Finset.mem_biUnion.mp hx
    rcases Finset.mem_insert.mp hu with rfl|hu
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hxu
      rcases hxu with rfl|rfl|rfl
      · exact Finset.mem_insert_of_mem ha
      · exact Finset.mem_insert_of_mem hb
      · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨u,hu,hxu⟩)))
  · intro hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨o,Finset.mem_insert_self _ _,by simp⟩))
    change x∈insert 0 (insert 1 (X.biUnion (fun u : Offer => {u.a,u.b,u.c}))) at hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    obtain ⟨u,hu,hxu⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨u,Finset.mem_insert_of_mem hu,hxu⟩))

#print axioms off_fresh_birth_vertices_insert
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
