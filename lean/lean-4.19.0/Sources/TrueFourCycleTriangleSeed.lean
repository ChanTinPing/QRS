module

public import TrueFourCycleMarkedBraceSupport
public import BookJointSurvivalPairedCut
public import BookJointSurvivalRows
@[expose] public section

/-! Exact specialization of the previously verified planted-wedge
disabled catalogue to a true triangle with its three resources as
seed roots. This makes the existing seed ledger available on precisely
the globally disabled roster used by the marginal equation. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance : BEq Edge := instBEqOfDecidableEq

theorem triangleSeed_enabled_iff_ne (T U : Offer) :
    enabled (faceEdges T) U = true ↔ U ≠ T := by
  rw [enabled,decide_eq_true_eq]
  constructor
  · intro h he
    subst U
    rw [Finset.inter_self,faceEdges_card] at h
    omega
  · intro h
    by_contra! hb
    obtain ⟨e,he,f,hf,hne⟩ := Finset.one_lt_card.mp
      (show 1 < (faceEdges U ∩ faceEdges T).card by omega)
    exact h (offer_eq_of_two_edges hne
      (Finset.mem_inter.mp he).1 (Finset.mem_inter.mp hf).1
      (Finset.mem_inter.mp he).2 (Finset.mem_inter.mp hf).2)

theorem disabled_catalogue_triangleSeed (S : Finset Offer) (T : Offer) :
    enabledList (faceEdges T) S = S.erase T := by
  ext U
  simp only [enabledList,Finset.mem_filter,triangleSeed_enabled_iff_ne,Finset.mem_erase]
  exact and_comm

theorem triangleSeed_same_edges (T : Offer) :
    extraSupport (faceEdges T) = faceVerts T := by
  ext x
  simp only [extraSupport,Finset.mem_biUnion,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨e,he,hx⟩
    have h := face_edge_endpoints he
    rcases hx with hx | hx
    · exact hx.symm ▸ h.1
    · exact hx.symm ▸ h.2
  · intro hx
    rcases mem_faceVerts.mp hx with hx | hx | hx
    · refine ⟨(T.a,T.b),?_,Or.inl hx⟩
      simp [Offer.edges]
    · refine ⟨(T.a,T.b),?_,Or.inr hx⟩
      simp [Offer.edges]
    · refine ⟨(T.b,T.c),?_,Or.inr hx⟩
      simp [Offer.edges]

/-- Initially there is no uncharged geometric defect in the planted
three-root triangle. Its three edges are seed edges, and its unique
triangle type is already absent from the actual catalogue. -/
theorem triangleSeed_initial_within (g : Graph) (T : Offer)
    (hCan : ∀ e ∈ g, e.1 < e.2) (hT : Eligible g T) :
    within (extraSupport (faceEdges T)) g.toFinset = faceEdges T := by
  rw [triangleSeed_same_edges]
  ext e
  rw [within,Finset.mem_filter,List.mem_toFinset]
  constructor
  · rintro ⟨he,ha,hb⟩
    have hxy := hCan e he
    rw [← show edge e.1 e.2 = e from edge_of_le hxy.le]
    exact edge_mem_faceEdges_iff.mpr ⟨ha,hb,hxy.ne⟩
  · intro he
    exact ⟨eligible_iff_edges.mp hT _ (mem_faceEdges.mp he),face_edge_endpoints he⟩

theorem triangleSeed_initial_extra_empty (g : Graph) (T : Offer)
    (hCan : ∀ e ∈ g, e.1 < e.2) (hT : Eligible g T) :
    within (extraSupport (faceEdges T)) g.toFinset \ faceEdges T = ∅ := by
  rw [triangleSeed_initial_within g T hCan hT,Finset.sdiff_self]

end
end JSP960.TrueFourCycle
