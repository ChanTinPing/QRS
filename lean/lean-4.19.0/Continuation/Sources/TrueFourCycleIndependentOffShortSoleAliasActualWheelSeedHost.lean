module

public import TrueFourCycleIndependentOffShortSoleAliasJoinedRimEdges
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

private theorem off_short_alias_joined_spoke_subset (x : ℕ) (L R : List ℕ) (G : Graph)
    (hL : L.toFinset.image (edge x)⊆G.toFinset)
    (hR : R.toFinset.image (edge x)⊆G.toFinset) :
    (offShortAliasJoinedRim L R).toFinset.image (edge x)⊆G.toFinset := by
  intro e he
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
  have hv' := List.mem_toFinset.mp hv
  unfold offShortAliasJoinedRim at hv'
  rcases List.mem_append.mp hv' with h|h
  · exact hL (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr h))
  · exact hR (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr
      (List.mem_reverse.mp (List.mem_of_mem_drop h))))

/-- Distinct initial exits: the σ edge is the literal closing rim
edge. It belongs to the same graph as both real arms. -/
theorem off_short_alias_distinct_exit_seed_in_host
    (N : ℕ) (G : Graph) (σ : Offer) (x s t y : ℕ)
    (L R M : List ℕ) (A B : DegreeGateWord)
    (hσ : σ∈liveProposals (physicalCompleteOffers N) G)
    (hFace : faceEdges σ={edge x s,edge x t,edge s t})
    (hL : OffShortAliasRimTrace x s L A) (hR : OffShortAliasRimTrace x t R B)
    (hA : ∀ q∈A,q.1∈liveProposals (physicalCompleteOffers N) G)
    (hB : ∀ q∈B,q.1∈liveProposals (physicalCompleteOffers N) G)
    (hX₁ : x∉s::L) (hX₂ : x∉t::R)
    (hY₁ : (s::L).getLast?=some y) (hY₂ : (t::R).getLast?=some y)
    (hJoin : offShortAliasJoinedRim (s::L) (t::R)=s::M++[t]) :
    offShortAliasWheelSeed x s t M⊆G.toFinset := by
  have hF := off_short_actual_sigma_face_in_host N G σ hσ
  rw [hFace] at hF
  have hs : edge x s∈G.toFinset := hF (by simp)
  have ht : edge x t∈G.toFinset := hF (by simp)
  have hst : edge s t∈G.toFinset := hF (by simp)
  obtain ⟨hPL,hSL⟩ := off_short_actual_rim_path_in_host N G x s L A hL hA hs hX₁
  obtain ⟨hPR,hSR⟩ := off_short_actual_rim_path_in_host N G x t R B hR hB ht hX₂
  have hJ : offShortAliasRimPathEdges (s::M++[t])⊆G.toFinset := by
    rw [←hJoin,off_short_alias_joined_has_actual_edges _ _ y hY₁ hY₂]
    exact Finset.union_subset hPL hPR
  have hW := off_short_alias_joined_spoke_subset x (s::L) (t::R) G hSL hSR
  rw [hJoin] at hW
  exact Finset.union_subset (Finset.insert_subset_iff.mpr ⟨hst,hJ⟩) hW

/-- Shared initial exit: both extra edges through σ's off-rim third
vertex remain literally live in the original host. The closing
edge was the final edge in the joined actual path. -/
theorem off_short_alias_shared_exit_seed_in_host
    (N : ℕ) (G : Graph) (σ : Offer) (x s t z y : ℕ)
    (L R M : List ℕ) (A B : DegreeGateWord)
    (hσ : σ∈liveProposals (physicalCompleteOffers N) G)
    (hFace : faceEdges σ={edge x s,edge x z,edge s z})
    (hL : OffShortAliasRimTrace x s L A) (hR : OffShortAliasRimTrace x s R B)
    (hA : ∀ q∈A,q.1∈liveProposals (physicalCompleteOffers N) G)
    (hB : ∀ q∈B,q.1∈liveProposals (physicalCompleteOffers N) G)
    (hX₁ : x∉s::L) (hX₂ : x∉s::R)
    (hY₁ : (s::L).getLast?=some y) (hY₂ : (s::R).getLast?=some y)
    (hJoin : offShortAliasJoinedRim (s::L) (s::R)=(s::M++[t])++[s]) :
    offShortAliasExtendedWheelSeed x s t z M⊆G.toFinset := by
  have hF := off_short_actual_sigma_face_in_host N G σ hσ
  rw [hFace] at hF
  have hs : edge x s∈G.toFinset := hF (by simp)
  obtain ⟨hPL,hSL⟩ := off_short_actual_rim_path_in_host N G x s L A hL hA hs hX₁
  obtain ⟨hPR,hSR⟩ := off_short_actual_rim_path_in_host N G x s R B hR hB hs hX₂
  have hJ : offShortAliasRimPathEdges ((s::M++[t])++[s])⊆G.toFinset := by
    rw [←hJoin,off_short_alias_joined_has_actual_edges _ _ y hY₁ hY₂]
    exact Finset.union_subset hPL hPR
  have hClose : (s::M++[t]).getLast?=some t :=
    List.getLast?_append_cons (s::M) t []
  rw [off_short_alias_rim_path_append_at_last _ _ t hClose] at hJ
  have hP : insert (edge s t) (offShortAliasRimPathEdges (s::M++[t]))⊆G.toFinset := by
    have hJ' : offShortAliasRimPathEdges (s::M++[t])∪{edge s t}⊆G.toFinset := by
      simpa [offShortAliasRimPathEdges,edge_comm] using hJ
    rw [Finset.union_comm,←Finset.insert_empty,Finset.insert_union,Finset.empty_union] at hJ'
    exact hJ'
  have hW := off_short_alias_joined_spoke_subset x (s::L) (s::R) G hSL hSR
  rw [hJoin] at hW
  have hS : (s::M++[t]).toFinset.image (edge x)⊆G.toFinset := by
    intro e he
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp he
    exact hW (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr
      (List.mem_append_left _ (List.mem_toFinset.mp hj))))
  unfold offShortAliasExtendedWheelSeed
  exact Finset.insert_subset_iff.mpr ⟨hF (by simp),
    Finset.insert_subset_iff.mpr ⟨hF (by simp),Finset.union_subset hP hS⟩⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
