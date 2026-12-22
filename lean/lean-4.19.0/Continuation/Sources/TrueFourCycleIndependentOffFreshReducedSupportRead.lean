module

public import TrueFourCycleIndependentOffFreshBothArmsPaintedSupport
public import TrueFourCycleIndependentOffFreshJoinedSupport
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem off_fresh_actual_enrolled_union_tops
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (t u : Offer) (ht : t∈S.roster) (hu : u∈S.roster) :
    let L := degreeGateAncestralBirths S hs (degreeGateBirthParent t) (S.live t ht).1
    let R := degreeGateAncestralBirths S hs (degreeGateBirthParent u) (S.live u hu).1
    degreeGateEdgeVertices (degreeGatePositiveSupport (L.toFinset∪R.toFinset)) =
      (0::1::(L.map Offer.c ++ R.map Offer.c)).toFinset := by
  intro L R
  rw [show _=degreeGateBirthVertices (L.toFinset∪R.toFinset) from
      off_fresh_actual_enrolled_support_exact S hs t u ht hu,
    off_fresh_birth_vertices_union]
  have hL := off_fresh_actual_ancestor_vertices_tops S hs (degreeGateBirthParent t) (S.live t ht).1
  have hR := off_fresh_actual_ancestor_vertices_tops S hs (degreeGateBirthParent u) (S.live u hu).1
  change degreeGateBirthVertices L.toFinset = _ at hL
  change degreeGateBirthVertices R.toFinset = _ at hR
  rw [hL,hR]
  ext x
  simp only [Finset.mem_union,Finset.mem_insert,List.mem_toFinset,List.mem_cons,List.mem_append]
  tauto

/-- Enumerate the reduced support directly from the real ancestor
top lists. Both lists start with the common trunk, and the right
last step supplies only the second formal copy of the meeting point. -/
theorem off_fresh_reduced_top_support_read
    (L R P A B : List ℕ) (c : ℕ)
    (hL : L=P++A) (hR : R=P++B++[c])
    (hNo : c∉(0::1::(P++A++B))) :
    ∀ x, x∈(0::1::(P++A++B)) ↔
      x∈((↑((0::1::(L++R)).toFinset) : Set ℕ)\{c}) := by
  intro x
  rw [hL,hR]
  simp only [Finset.mem_coe,List.mem_toFinset,Set.mem_sdiff,Set.mem_singleton_iff,
    List.mem_cons,List.mem_append,List.not_mem_nil,or_false]
  constructor
  · intro h
    refine ⟨by tauto,?_⟩
    intro hxc
    subst x
    exact hNo (by simpa only [List.mem_cons,List.mem_append] using h)
  · rintro ⟨hx,hxc⟩
    tauto

#print axioms off_fresh_actual_enrolled_union_tops
#print axioms off_fresh_reduced_top_support_read
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
