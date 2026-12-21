module

public import TrueFourCycleEffectiveSignedResourceProxyPathOccupiedPairEquiv
public import TrueFourCycleEffectiveSignedResourceProxyPathOrientedIncidenceBranches
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical
noncomputable section

private theorem effective_proxy_endpoint_face_mem {T : Offer} {e : Edge} {u : ℕ}
    (he : e∈faceEdges T) (hu : endpointOf e u) :
    u∈faceVerts T ∧ offEndpoint u e∈faceVerts T := by
  obtain ⟨h₁,h₂⟩ := face_edge_endpoints he
  constructor
  · rcases hu with h|h <;> subst u <;> assumption
  · unfold offEndpoint
    split <;> assumption

/-- Recover the actual triangle's three labelled vertices from the
fixed two different spokes. This provides the hSeed equality in
the exact occupied word equivalence, not just two present edges. -/
theorem effective_proxy_occupied_pair_face_verts
    {g : Graph} (hSort : ∀ e∈g.toFinset,e.1<e.2)
    (T : Offer) (u : GraphVertex g) (x y : effectivePhysicalSpoke g u)
    (hx : x.val.val∈faceEdges T) (hy : y.val.val∈faceEdges T)
    (hNe : x.val.val≠y.val.val) :
    faceVerts T={u.val,offEndpoint u.val x.val.val,offEndpoint u.val y.val.val} := by
  let a := offEndpoint u.val x.val.val
  let b := offEndpoint u.val y.val.val
  have hEa := star_edge_offEndpoint u.val x.val.val (hSort _ x.val.property) x.property
  have hEb := star_edge_offEndpoint u.val y.val.val (hSort _ y.val.property) y.property
  have hAB : a≠b := by
    intro h
    exact hNe (hEa.1.symm.trans ((congrArg (edge u.val) h).trans hEb.1))
  obtain ⟨hu,ha⟩ := effective_proxy_endpoint_face_mem hx x.property
  obtain ⟨_,hb⟩ := effective_proxy_endpoint_face_mem hy y.property
  have hSub : ({u.val,a,b}:Finset ℕ)⊆faceVerts T := by
    intro c hc
    simp only [mem_insert,mem_singleton] at hc
    rcases hc with rfl|rfl|rfl <;> assumption
  have hCard : ({u.val,a,b}:Finset ℕ).card=3 := by
    have ha' : a≠u.val := hEa.2
    have hb' : b≠u.val := hEb.2
    simp [ha'.symm,hb'.symm,hAB]
  exact (Finset.eq_of_subset_of_card_le hSub (by rw [hCard,faceVerts_card])).symm

#print axioms effective_proxy_occupied_pair_face_verts
end
end JSP960.TrueFourCycle
