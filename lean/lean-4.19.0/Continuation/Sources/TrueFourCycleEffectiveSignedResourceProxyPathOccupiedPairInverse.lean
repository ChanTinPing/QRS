module

public import TrueFourCycleEffectiveSignedResourceProxyPathTriadIncidenceChart
public import BookSingleSurvivalAllPairPool
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Matrix JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookSingleSurvival.AllPairPool
open scoped Classical
noncomputable section

/-- Every actual occupied ordered star entry closes one actual live
triangle, with exactly the displayed two endpoints and closing edge.
This supplies the reverse direction when summing a grouped active
pair over the occupied mask. -/
theorem effective_proxy_occupied_pair_is_actual_seed
    (g : Graph) (hSort : ∀ e∈g.toFinset,e.1<e.2)
    (u : GraphVertex g) (x y : effectivePhysicalSpoke g u) (D : ℝ)
    (hMask : effectivePhysicalLink g u D x y≠0) :
    ∃ T : Offer,Eligible g T ∧
      faceEdges T={x.val.val,y.val.val,
        edge (offEndpoint u.val x.val.val) (offEndpoint u.val y.val.val)} := by
  let X := offEndpoint u.val x.val.val
  let Y := offEndpoint u.val y.val.val
  have hx := star_edge_offEndpoint u.val x.val.val (hSort _ x.val.property) x.property
  have hy := star_edge_offEndpoint u.val y.val.val (hSort _ y.val.property) y.property
  have hClose : X≠Y ∧ edge X Y∈g.toFinset := by
    by_contra H
    apply hMask
    unfold effectivePhysicalLink
    exact ite_eq_right H
  obtain ⟨T,hT⟩:=offer_exists_on_three u.val X Y hx.2.symm hy.2 hClose.1.symm
  have H : faceEdges T={x.val.val,y.val.val,edge X Y} := by
    rw [face_edges_three T u.val X Y hx.2.symm hy.2 hClose.1.symm hT]
    rw [hx.1,hy.1]
  refine ⟨T,eligible_iff_edges.mpr ?_,H⟩
  intro f hf
  have hf' := mem_faceEdges.mpr hf
  rw [H] at hf'
  simp only [mem_insert,mem_singleton] at hf'
  exact List.mem_toFinset.mp (by
    rcases hf' with rfl|rfl|rfl
    exacts [x.val.property,y.val.property,hClose.2])

#print axioms effective_proxy_occupied_pair_is_actual_seed
end
end JSP960.TrueFourCycle
