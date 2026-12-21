module

public import TrueFourCycleIndependentOffFreshPositiveAncestorBirth
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- All actual visited rows lift inside the enrolled positive
endpoints, including unchosen siblings. It suffices to account for
births on the selected positive spine, not all clocks in the cover. -/
theorem off_fresh_actual_visit_enrolled_lift
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (T : Finset Offer) (hT : degreeGateTyped S T)
    (v : Edge) (hv : v∈S.graph) (U : Set ℕ)
    (hZero : 0∈U) (hOne : 1∈U)
    (hU : ∀ t∈degreeGateAncestralBirths S hs v hv,t.a∈U ∧ t.b∈U ∧ t.c∈U)
    (W : DegreeGateWord) :
    let e := degreeGateOrderedState (S.φ 0,S.φ 1)
    let V := degreeGateResourceAddress S hs v hv
    DegreeGateSpineVisits e V W →
    ∃ r : Edge,∃ hr : r∈S.graph,
      r.1∈U ∧ r.2∈U ∧ degreeGateResourceAddress S hs r hr=W ∧
      degreeGatePaintEdge S.φ r=degreeGateWordEnd e W := by
  intro e V hVisit
  have hV : degreeGateAllowedWord T e none V :=
    degree_gate_address_allowed S hs T hT v hv
  rcases (degree_gate_visits_decompose T e none V W hV).mp hVisit with h|⟨q,hq,hChild⟩
  · subst W
    refine ⟨(0,1),hs.root_mem,hZero,hOne,degree_gate_resource_address_root S hs,?_⟩
    rfl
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
    obtain ⟨ha,hb,hc⟩ := hU t hBirth
    have hEnds : r.1∈U ∧ r.2∈U := by
      rcases hR with hR|hR
      · simpa only [hR,Prod.fst,Prod.snd] using And.intro ha hc
      · simpa only [hR,Prod.fst,Prod.snd] using And.intro hb hc
    exact ⟨r,hr,hEnds.1,hEnds.2,hAddr.trans hW,hPaint.trans hEnd.symm⟩

#print axioms off_fresh_actual_visit_enrolled_lift
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
