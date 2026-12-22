module

public import TrueFourCycleEffectiveSignedResourceProxyPathOccupiedPairFaceVerts
public import TrueFourCycleEffectiveSignedResourceProxyPathCommonArm
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical
noncomputable section

/-- The passive port of the active comparison is precisely the third
literal resource of the offered triangle. This is an equality on the
same stopped host, not a survival comparison with a generic Q port. -/
theorem effective_proxy_signed_slot_closure_rim
    {g : Graph} (hSort : ∀ e∈g.toFinset,e.1<e.2)
    (T : Offer) (r : Fin 3→CutEdge g) (hr : Function.Injective r)
    (hFace : ∀ i,(r i).val∈faceEdges T)
    (u : GraphVertex g) (x y : effectivePhysicalSpoke g u)
    (hx : x.val=r 0) (hy : y.val=r 1)
    (P : CutEdge g→ℝ→ℝ) (t : ℝ) :
    effectiveProxyRimField g u P y x t=P (r 2) t := by
  classical
  let a := offEndpoint u.val x.val.val
  let b := offEndpoint u.val y.val.val
  have hA := star_edge_offEndpoint u.val x.val.val (hSort _ x.val.property) x.property
  have hB := star_edge_offEndpoint u.val y.val.val (hSort _ y.val.property) y.property
  have hxy : x.val.val≠y.val.val := by
    rw [hx,hy]
    intro h
    exact (by decide : (0:Fin 3)≠1) (hr (Subtype.ext h))
  have hne : a≠b := by
    intro h
    apply hxy
    exact hA.1.symm.trans ((congrArg (edge u.val) h).trans hB.1)
  have hVerts := effective_proxy_occupied_pair_face_verts hSort T u x y
    (hx.symm ▸ hFace 0) (hy.symm ▸ hFace 1) hxy
  have hEdges : faceEdges T={(r 0).val,(r 1).val,edge a b} := by
    rw [JSP960.BookSingleSurvival.AllPairPool.face_edges_three T u.val a b hA.2.symm hB.2 hne.symm hVerts,
      hA.1,hB.1,hx,hy]
  have h2 := hFace 2
  rw [hEdges] at h2
  simp only [mem_insert,mem_singleton] at h2
  have hThird : (r 2).val=edge a b := by
    rcases h2 with h|h|h
    · exact False.elim ((by decide : (2:Fin 3)≠0) (hr (Subtype.ext h)))
    · exact False.elim ((by decide : (2:Fin 3)≠1) (hr (Subtype.ext h)))
    · exact h
  have hyx : edge b a=(r 2).val := (edge_comm _ _).trans hThird.symm
  have hMem : edge b a∈g.toFinset := hyx.symm ▸ (r 2).property
  unfold effectiveProxyRimField
  change (if h : b≠a ∧ edge b a∈g.toFinset then P ⟨edge b a,h.2⟩ t else 0)=_
  rw [dite_eq_left ⟨hne.symm,hMem⟩]
  exact congrArg (fun e : CutEdge g=>P e t) (Subtype.ext hyx)

#print axioms effective_proxy_signed_slot_closure_rim
end
end JSP960.TrueFourCycle
