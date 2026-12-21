module

public import TrueFourCycleEffectiveSignedResourceProxyPathRetainedWheelBijection
public import TrueFourCycleEffectiveSignedResourceProxyPathNativeClosedChart
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookSingleSurvival.AllPairPool
open scoped Classical
noncomputable section

/-- Exact reverse chart retaining the original fixed seed and
distinguished physical endpoint.  It does not choose a new T after
the shape comparison. The determined ordered word is unique at the
fixed anchor. -/
theorem effective_proxy_retained_wheel_fixed_seed_fibre
    {N q k : ℕ} {g : Graph} {D : ℝ} {T : Offer} {first : Edge}
    (y : effectivePhysicalClosedPath g k D)
    (hSort : ∀ e∈g.toFinset,e.1<e.2)
    (hBound : ∀ e∈g.toFinset,e.2<N)
    (hk : 3≤k+2) (hDepth : k+2≤2*q)
    (hSeed : faceVerts T={y.1.val,
      offEndpoint y.1.val (y.2.1 0).1.1,
      offEndpoint y.1.val (y.2.1 (Fin.last (k+2))).1.1})
    (hFirst : first=(y.2.1 0).1.1)
    (hNoExtra : ∀ xs : Fin (k+3)↪ℕ,
      (∀ j,offEndpoint y.1.val (y.2.1 j).1.1=xs j) →
      within (conePathVertices y.1.val xs) g.toFinset⊆conePathCore y.1.val xs) :
    ∃! xs : Fin (k+3)↪ℕ,
      (∀ j,offEndpoint y.1.val (y.2.1 j).1.1=xs j) ∧
      (OwnedMarkedCore.cone y.1.val (k+2) xs).valid T g first ∧
      OwnedMarkedCore.cone y.1.val (k+2) xs∈nativeOwnedCoreRoster N q := by
  obtain ⟨xs,hxs,hNe,hCore⟩:=effective_proxy_physical_ring_has_cone_resources y hSort
  have hV := effective_physical_graph_vertex_bound N g y.1 hSort hBound
  have hLabels (j : Fin (k+3)) : xs j<N := by
    rw [←hxs j]
    exact (effectivePhysicalRimOf N g y.1 hSort hBound (y.2.1 j)).isLt
  have hSeed' : faceVerts T={y.1.val,xs 0,xs (Fin.last (k+2))} := by
    simpa only [hxs] using hSeed
  have hFirst' : first=coneSpoke y.1.val xs 0 := by
    rw [hFirst]
    change (y.2.1 0).1.1=edge y.1.val (xs 0)
    rw [←hxs]
    exact (star_edge_offEndpoint y.1.val (y.2.1 0).1.1
      (hSort _ (y.2.1 0).1.2) (y.2.1 0).2).1.symm
  have hInduced := Finset.Subset.antisymm (hNoExtra xs hxs)
    (effective_proxy_core_edges_induced_inner _ xs _ hCore)
  refine ⟨xs,⟨hxs,effective_proxy_native_cone_of_induced_path xs
    hk hDepth hV hLabels hNe hSeed' hFirst' hInduced⟩,?_⟩
  intro z hz
  apply Function.Embedding.ext
  intro j
  exact (hz.1 j).symm.trans (hxs j)

/-- The forward chart is equally single-valued.  The sorted physical
edge representation is needed for injectivity of the off-endpoint. -/
theorem effective_proxy_native_cone_closed_walk_unique
    {L : ℕ} {T : Offer} {g : Graph} {first : Edge}
    (u : GraphVertex g) (xs : Fin (L+1)↪ℕ)
    (hSort : ∀ e∈g.toFinset,e.1<e.2)
    (h : (OwnedMarkedCore.cone u.val L xs).valid T g first) :
    ∃! y : Fin (L+1)↪effectivePhysicalSpoke g u,
      (∀ j,offEndpoint u.val (y j).1.1=xs j) ∧
      (∀ j : Fin L,∀ D : ℝ,effectivePhysicalLink g u D (y j.castSucc) (y j.succ)=D⁻¹) ∧
      ∀ D : ℝ,effectivePhysicalLink g u D (y (Fin.last L)) (y 0)=D⁻¹ := by
  obtain ⟨y,hy⟩:=effective_proxy_native_cone_closed_walk u xs h
  refine ⟨y,hy,?_⟩
  intro z hz
  apply Function.Embedding.ext
  intro j
  apply effective_physical_offendpoint_injective g u hSort
  exact (hz.1 j).trans (hy.1 j).symm

#print axioms effective_proxy_retained_wheel_fixed_seed_fibre
#print axioms effective_proxy_native_cone_closed_walk_unique
end
end JSP960.TrueFourCycle
