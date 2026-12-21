module

public import TrueFourCycleEffectiveSignedResourceProxyPathPhysicalRingCore
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookSingleSurvival.AllPairPool
open Finset
open scoped Classical
noncomputable section

theorem effective_proxy_core_edges_induced_inner {L : ℕ} (v : ℕ) (xs : Fin (L+1)↪ℕ)
    (G : Finset Edge) (hG : conePathCore v xs⊆G) :
    conePathCore v xs⊆within (conePathVertices v xs) G := by
  have hv : v∈conePathVertices v xs := mem_insert_self _ _
  have hs (i : Fin (L+1)) : xs i∈conePathVertices v xs :=
    mem_insert_of_mem (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  have hW (a b : ℕ) (ha : a∈conePathVertices v xs) (hb : b∈conePathVertices v xs)
      (he : edge a b∈G) : edge a b∈within (conePathVertices v xs) G := by
    apply mem_filter.mpr
    refine ⟨he,?_⟩
    rcases le_total a b with H|H
    · simpa [edge,min_eq_left H,max_eq_right H] using And.intro ha hb
    · simpa [edge,min_eq_right H,max_eq_left H] using And.intro hb ha
  intro e he
  have h := hG he
  rcases mem_insert.mp he with H|H
  · rw [H] at h ⊢
    exact hW _ _ (hs 0) (hs (Fin.last L)) h
  · rcases mem_union.mp H with hS|hR
    · obtain ⟨j,_,rfl⟩:=mem_image.mp hS
      exact hW _ _ hv (hs j) h
    · obtain ⟨j,_,rfl⟩:=mem_image.mp hR
      exact hW _ _ (hs j.castSucc) (hs j.succ) h

/-- An induced ordered physical wheel at admissible length is really
in the native scope. The extra-edge restriction below is explicit:
unrestricted matrix words, repeats and chords are not identified with
the actual induced roster without the corresponding error bounds. -/
theorem effective_proxy_closed_path_retained_native
    {N q k : ℕ} {g : Graph} {D : ℝ} (y : effectivePhysicalClosedPath g k D)
    (hSort : ∀ e∈g.toFinset,e.1<e.2) (hBound : ∀ e∈g.toFinset,e.2<N)
    (hk : 3≤k+2) (hDepth : k+2≤2*q)
    (hNoExtra : ∀ xs : Fin (k+3)↪ℕ,
      (∀ j,offEndpoint y.1.val (y.2.1 j).1.1=xs j) →
      within (conePathVertices y.1.val xs) g.toFinset⊆conePathCore y.1.val xs) :
    ∃ (xs : Fin (k+3)↪ℕ) (T : Offer),
      (∀ j,offEndpoint y.1.val (y.2.1 j).1.1=xs j) ∧
      (OwnedMarkedCore.cone y.1.val (k+2) xs).valid T g (coneSpoke y.1.val xs 0) ∧
      OwnedMarkedCore.cone y.1.val (k+2) xs∈nativeOwnedCoreRoster N q := by
  obtain ⟨xs,hxs,hNe,hCore⟩:=effective_proxy_physical_ring_has_cone_resources y hSort
  have hV := effective_physical_graph_vertex_bound N g y.1 hSort hBound
  have hLabels (j : Fin (k+3)) : xs j<N := by
    rw [←hxs j]
    exact (effectivePhysicalRimOf N g y.1 hSort hBound (y.2.1 j)).isLt
  have hEnd : xs (Fin.last (k+2))≠xs 0 := by
    intro H
    have H' := congrArg Fin.val (xs.injective H)
    change k+2=0 at H'
    omega
  obtain ⟨T,hT⟩:=offer_exists_on_three y.1.val (xs 0) (xs (Fin.last (k+2)))
    (hNe 0) (hNe (Fin.last (k+2))).symm hEnd
  have hInduced := Finset.Subset.antisymm (hNoExtra xs hxs)
    (effective_proxy_core_edges_induced_inner _ xs _ hCore)
  exact ⟨xs,T,hxs,effective_proxy_native_cone_of_induced_path xs hk hDepth hV hLabels hNe hT rfl hInduced⟩

#print axioms effective_proxy_closed_path_retained_native
end
end JSP960.TrueFourCycle
