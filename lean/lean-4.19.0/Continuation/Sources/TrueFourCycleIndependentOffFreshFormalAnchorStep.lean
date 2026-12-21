module

public import TrueFourCycleIndependentOffFreshTwoRebuiltArms
public import TrueFourCycleIndependentOffFreshLiftVisitedChild
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- If the actual arm keeps the physical image of the retained
anchor, the unique lifted child keeps that very formal anchor,
not any other label elsewhere in the atlas with the same paint. -/
theorem off_fresh_lift_keeps_the_same_formal_anchor
    (S : DegreeGateCoverChart) (t : Offer) (ht : t∈S.roster)
    (a : ℕ) (z : Edge) (ha : a=t.a ∨ a=t.b)
    (hz : z∈t.edges)
    (hPaint : degreeGatePaintEdge S.φ z=canonicalEdge (S.φ a) (S.φ t.c)) :
    z=(a,t.c) := by
  have hOne : (a,t.c)∈t.edges := by
    rcases ha with rfl|rfl <;> simp [Offer.edges]
  have hTwo : degreeGatePaintEdge S.φ (a,t.c)=canonicalEdge (S.φ a) (S.φ t.c) := rfl
  exact (degree_gate_local_edge_bijective S t ht).2.1
    (List.mem_toFinset.mpr hz) (List.mem_toFinset.mpr hOne) (hPaint.trans hTwo.symm)

/-- Move one native read along a formally anchored lift. The
child/label transport is exact on actual resource addresses. -/
theorem off_fresh_native_anchored_step_lift
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (t : Offer) (ht : t∈S.roster) (q : DegreeGateWordOffer) (f : Edge)
    (a : ℕ) (ha : a=t.a ∨ a=t.b)
    (hAddr : degreeGateResourceAddress S hs (degreeGateBirthParent t) (S.live t ht).1=q.1)
    (hFocus : degreeGatePaintEdge S.φ (degreeGateBirthParent t)=f)
    (hType : S.physical t=q.2)
    (hy : canonicalEdge (S.φ a) (S.φ t.c)∈degreeGateFirstChildren f q.2) :
    ∃ hv : (a,t.c)∈S.graph,
      degreeGateResourceAddress S hs (a,t.c) hv=
        q.1++[(q.2,canonicalEdge (S.φ a) (S.φ t.c))] := by
  obtain ⟨z,hz,hBorn,hPaint,hPath⟩ := off_fresh_lift_visited_child S hs t ht q f _ hAddr hFocus hType hy
  have hz' : z∈t.edges := by
    rcases hBorn with rfl|rfl <;> simp [Offer.edges]
  have he := off_fresh_lift_keeps_the_same_formal_anchor S t ht a z ha hz' hPaint
  subst z
  exact ⟨hz,hPath⟩

#print axioms off_fresh_native_anchored_step_lift
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
