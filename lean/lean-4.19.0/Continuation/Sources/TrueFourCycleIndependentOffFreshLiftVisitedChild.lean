module

public import TrueFourCycleIndependentOffFreshActualSignedRelativeCoefficientOne
public import TrueFourCycleIndependentOffFreshActualRepeatEnds
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- Given the actual positive ancestor's synthetic offer, either
physical child row lifts to an endpoint of that very offer. Its
unique birth gives its literal word, including the alternate sibling
which was not followed by the selected spine. -/
theorem off_fresh_lift_visited_child
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (u : Offer) (hu : u∈S.roster) (q : DegreeGateWordOffer) (f y : Edge)
    (hAddr : degreeGateResourceAddress S hs (degreeGateBirthParent u) (S.live u hu).1=q.1)
    (hFocus : degreeGatePaintEdge S.φ (degreeGateBirthParent u)=f)
    (hType : S.physical u=q.2)
    (hy : y∈degreeGateFirstChildren f q.2) :
    ∃ v : Edge,∃ hv : v∈S.graph,
      degreeGateBirthChild u v ∧ degreeGatePaintEdge S.φ v=y ∧
      degreeGateResourceAddress S hs v hv=q.1++[(q.2,y)] := by
  have hChild := mem_erase.mp hy
  have hY : y∈(S.physical u).edges := hType.symm ▸ (List.mem_toFinset.mp hChild.2)
  obtain ⟨v,⟨hV,hPaint⟩,_⟩ := degree_gate_local_edge_unique S u hu y hY
  have hVT : v≠degreeGateBirthParent u := by
    intro h
    apply hChild.1
    simpa only [h,hFocus] using hPaint.symm
  have hBirth : degreeGateBirthChild u v := by
    have hh : v=degreeGateBirthParent u ∨ v=(u.a,u.c) ∨ v=(u.b,u.c) := by
      simpa [Offer.edges,degreeGateBirthParent,or_comm,or_left_comm,or_assoc] using hV
    exact hh.resolve_left hVT
  have hv : v∈S.graph := (eligible_iff_edges.mp (S.live u hu)) _ hV
  have hRoot : v≠(0,1) := by
    intro h
    have hC : v.2=u.c := degree_gate_child_top u v hBirth
    rw [h] at hC
    have hB := u.bc
    have hA := u.ab
    omega
  let w := degreeGateBirthOf hs v hv hRoot
  have hw := degree_gate_birth_of_spec hs v hv hRoot
  obtain ⟨u₀,_,hUni⟩ := hs.unique_birth v hv hRoot
  have heq : w=u := (hUni w hw).trans (hUni u ⟨hu,hBirth⟩).symm
  refine ⟨v,hv,hBirth,hPaint,?_⟩
  rw [degree_gate_resource_address_step S hs v hv hRoot]
  change degreeGateResourceAddress S hs (degreeGateBirthParent w) _ ++
    [(S.physical w,degreeGatePaintEdge S.φ v)]=_
  simp only [heq,hAddr,hType,hPaint]

#print axioms off_fresh_lift_visited_child
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
