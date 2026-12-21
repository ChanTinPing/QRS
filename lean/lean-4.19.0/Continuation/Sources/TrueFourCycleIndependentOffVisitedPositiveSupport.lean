module

public import TrueFourCycleIndependentOffFreshActualVisitEnrolledLift
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Every row in a selected spine belongs to its literal positive
edge support, including the sibling of a selected child. -/
theorem off_native_actual_visited_positive_edge
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (T : Finset Offer) (hT : degreeGateTyped S T)
    (v : Edge) (hv : v∈S.graph) (W : DegreeGateWord) :
    let e := degreeGateOrderedState (S.φ 0,S.φ 1)
    let V := degreeGateResourceAddress S hs v hv
    DegreeGateSpineVisits e V W →
    ∃ r : Edge,∃ hr : r∈S.graph,
      r∈degreeGatePositiveSupport (degreeGateAncestralBirths S hs v hv).toFinset ∧
        degreeGateResourceAddress S hs r hr=W ∧
      degreeGatePaintEdge S.φ r=degreeGateWordEnd e W := by
  intro e V hVisit
  have hV : degreeGateAllowedWord T e none V :=
    degree_gate_address_allowed S hs T hT v hv
  rcases (degree_gate_visits_decompose T e none V W hV).mp hVisit with h|⟨q,hq,hChild⟩
  · subst W
    refine ⟨(0,1),hs.root_mem,?_,degree_gate_resource_address_root S hs,rfl⟩
    simp [degreeGatePositiveSupport]
  · obtain ⟨y,hy,hW⟩ := mem_image.mp hChild
    obtain ⟨t,ht,hType,hAddress,hBirth⟩ :=
      off_fresh_positive_ancestor_has_synthetic_birth S hs v hv q hq
    have hP' := degree_gate_address_current S hs (degreeGateBirthParent t) (S.live t ht).1
    change degreeGateWordEnd e (degreeGateResourceAddress S hs
      (degreeGateBirthParent t) (S.live t ht).1)=degreeGatePaintEdge S.φ (degreeGateBirthParent t) at hP'
    rw [hAddress] at hP'
    obtain ⟨r,hr,hR,hPaint,hAddr⟩ := off_fresh_lift_visited_child S hs t ht q
      (degreeGateWordEnd e q.1) y hAddress hP'.symm hType hy
    have hEnd : degreeGateWordEnd e W=y := by
      rw [←hW,degree_gate_word_end_append]
      rfl
    have hBirth' : t∈(degreeGateAncestralBirths S hs v hv).toFinset :=
      List.mem_toFinset.mpr hBirth
    have hPos : r∈degreeGatePositiveSupport (degreeGateAncestralBirths S hs v hv).toFinset := by
      unfold degreeGatePositiveSupport
      apply Finset.mem_insert_of_mem
      apply Finset.mem_biUnion.mpr
      refine ⟨t,hBirth',?_⟩
      rcases hR with hR|hR <;> simp [degreeGateBirthChild,hR]
    exact ⟨r,hr,hPos,hAddr.trans hW,hPaint.trans hEnd.symm⟩

#print axioms off_native_actual_visited_positive_edge
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
