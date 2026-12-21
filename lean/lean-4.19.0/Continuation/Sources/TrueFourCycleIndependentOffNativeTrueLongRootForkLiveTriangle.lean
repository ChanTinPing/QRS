module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkDepthTail
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- A relaxed link step becomes the unique literal live offer of
the same host, with no extra mark choices. The complete proposal
bank membership is derived from actual edge labels. -/
theorem off_native_link_three_live_offer
    (N : ℕ) (G : Graph) (hG : G.Sublist (physicalCompleteGraph N))
    (x s y : ℕ) (hxs : x≠s) (hxy : x≠y) (hsy : s≠y)
    (h₁ : edge x s∈G.toFinset) (h₂ : edge x y∈G.toFinset) (h₃ : edge s y∈G.toFinset) :
    ∃! q : Offer,q∈liveProposals (physicalCompleteOffers N) G ∧ faceVerts q={x,s,y} := by
  classical
  obtain ⟨q,hq⟩ := degree_gate_three_offer_exists x s y hxs hxy hsy
  change faceEdges q={edge x s,edge s y,edge x y} at hq
  have hx : x∈faceVerts q :=
    (edge_mem_faceEdges_iff.mp (show edge x s∈faceEdges q by rw [hq]; simp)).1
  have hs : s∈faceVerts q :=
    (edge_mem_faceEdges_iff.mp (show edge x s∈faceEdges q by rw [hq]; simp)).2.1
  have hy : y∈faceVerts q :=
    (edge_mem_faceEdges_iff.mp (show edge x y∈faceEdges q by rw [hq]; simp)).2.1
  have hFace : faceVerts q={x,s,y} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl <;> assumption
    · simp [faceVerts_card,hxs,hxy,hsy]
  have hHost : faceEdges q⊆G.toFinset := by
    intro e he
    rw [hq] at he
    simp only [mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl <;> assumption
  have hN : q.c<N := by
    have H : (q.b,q.c)∈faceEdges q := by simp [faceEdges,Offer.edges]
    exact (physicalCompleteGraph_labels N (hG.subset (List.mem_toFinset.mp (hHost H)))).2
  have hAll : faceVerts q⊆range N := by
    intro v hv
    simp only [faceVerts,mem_insert,mem_singleton] at hv
    rw [mem_range]
    rcases hv with rfl|rfl|rfl
    · exact (q.ab.trans q.bc).trans hN
    · exact q.bc.trans hN
    · exact hN
  have hEligible : Eligible G q := eligible_iff_edges.mpr fun e he=>List.mem_toFinset.mp (hHost (mem_faceEdges.mpr he))
  refine ⟨q,⟨mem_filter.mpr ⟨mem_physicalCompleteOffers.mpr hAll,hEligible⟩,hFace⟩,?_⟩
  intro t ht
  exact offer_eq_of_verts_eq (ht.2.trans hFace.symm)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
