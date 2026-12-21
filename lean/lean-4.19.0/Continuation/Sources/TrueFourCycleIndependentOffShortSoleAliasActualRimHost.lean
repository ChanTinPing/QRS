module

public import TrueFourCycleIndependentOffShortSoleAliasSigmaPivotTag
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- Every rim move is a literal live triangle on this host. Thus the
rim edge and both spokes of the move are real host edges, not only
elements of a projected chart over a separate catalogue. -/
theorem off_short_actual_rim_live_step
    (N : ℕ) (G : Graph) (x s y : ℕ) (τ : Offer) (e : Edge)
    (h : OffShortAliasRimTrace x s [y] [(τ,e)])
    (hτ : τ∈liveProposals (physicalCompleteOffers N) G)
    (hxs : x≠s) (hxy : x≠y) :
    edge s y∈G.toFinset ∧ edge x s∈G.toFinset ∧ edge x y∈G.toFinset := by
  have hE := (Finset.mem_filter.mp hτ).2
  have hFace : faceVerts τ={x,s,y} := h.1
  have hsy : s≠y := h.2.2.1
  have hx : x∈faceVerts τ := by rw [hFace]; simp
  have hs : s∈faceVerts τ := by rw [hFace]; simp
  have hy : y∈faceVerts τ := by rw [hFace]; simp
  have pay (r w : ℕ) (hr : r∈faceVerts τ) (hw : w∈faceVerts τ) (hne : r≠w) :
      edge r w∈G.toFinset :=
    List.mem_toFinset.mpr (eligible_iff_edges.mp hE _ (mem_faceEdges.mp
      (edge_mem_faceEdges_iff.mpr ⟨hr,hw,hne⟩)))
  exact ⟨pay s y hs hy hsy,pay x s hx hs hxs,pay x y hx hy hxy⟩

/-- The full physical rim path and all spokes of one actual arm
belong to the same host. The start spoke is a true exit of σ;
this also handles an empty arm without inventing a move. -/
theorem off_short_actual_rim_path_in_host
    (N : ℕ) (G : Graph) (x s : ℕ) (L : List ℕ) (W : DegreeGateWord)
    (hR : OffShortAliasRimTrace x s L W)
    (hTypes : ∀ q∈W,q.1∈liveProposals (physicalCompleteOffers N) G)
    (hSpoke : edge x s∈G.toFinset)
    (hX : x∉s::L) :
    offShortAliasRimPathEdges (s::L) ⊆ G.toFinset ∧
      (s::L).toFinset.image (edge x)⊆G.toFinset := by
  induction L generalizing s W with
  | nil => simp [offShortAliasRimPathEdges,hSpoke]
  | cons y L ih =>
    cases W with
    | nil => simp [OffShortAliasRimTrace] at hR
    | cons j W =>
      rcases j with ⟨τ,e⟩
      obtain ⟨hFace,hExit,hNe,hTail⟩ := hR
      have hxs : x≠s := fun h=>hX (h ▸ List.mem_cons_self)
      have hxy : x≠y := fun h=>hX (h ▸ List.mem_cons_of_mem s List.mem_cons_self)
      obtain ⟨hSE,_,hYE⟩ := off_short_actual_rim_live_step N G x s y τ e
        ⟨hFace,hExit,hNe,trivial⟩ (hTypes _ List.mem_cons_self) hxs hxy
      obtain ⟨hPath,hImage⟩ := ih y W hTail (fun q h=>hTypes q (List.mem_cons_of_mem _ h))
        hYE (fun h=>hX (List.mem_cons_of_mem _ h))
      constructor
      · rw [offShortAliasRimPathEdges]
        exact Finset.insert_subset_iff.mpr ⟨hSE,hPath⟩
      · rw [List.toFinset_cons,Finset.image_insert]
        exact Finset.insert_subset_iff.mpr ⟨hSpoke,hImage⟩

/-- Every σ edge, including the closing s--t edge for unequal exits
and both extension edges for equal exits, is in the same host. -/
theorem off_short_actual_sigma_face_in_host (N : ℕ) (G : Graph) (σ : Offer)
    (hσ : σ∈liveProposals (physicalCompleteOffers N) G) :
    faceEdges σ⊆G.toFinset := by
  intro e he
  exact List.mem_toFinset.mpr
    (eligible_iff_edges.mp (Finset.mem_filter.mp hσ).2 _ (mem_faceEdges.mp he))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
