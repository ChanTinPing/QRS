module

public import CriticalQueryTrueResidualForestChordClosedBlocks
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type*} [DecidableEq V]

/-- Pair tests on different sets of cut pieces factor exactly into
their real one-label marginals. The row plan may test adjacency,
aliasing, or any other finitely supported pair weight. -/
theorem forest_chart_disjoint_pair_tests (C : ForestMarkedChart V X)
    (H : Finset X) (T : Finset V) (rank : V→ℕ) (hC : C.Valid H T rank)
    (p : Option X) (hp : p.elim True (·∈H)) (μ : V→X→ℝ) (hμ : C.Marginals H T p μ)
    (J : List I) (hJ : J.Nodup) (a b i j : I→V) (K : I→X→X→ℝ)
    (hRoots : ∀ x∈J,a x≠b x)
    (hi : ∀ x∈J,i x∈forestChartPiece C T rank (a x))
    (hj : ∀ x∈J,j x∈forestChartPiece C T rank (b x))
    (hDis : ∀ x∈J,∀ y∈J,x≠y →
      Disjoint (forestChartPiece C T rank (a x)∪forestChartPiece C T rank (b x))
        (forestChartPiece C T rank (a y)∪forestChartPiece C T rank (b y)))
    (f : V→X) (hf : ∀ k,f k∈H) :
    let S := fun x=>forestChartPiece C T rank (a x)∪forestChartPiece C T rank (b x)
    forestChartIntegrate H (J.flatMap (fun x=>(S x).toList))
      (fun g=>(J.map (fun x=>forestChartWeighted C (S x) p
        (fun q=>K x (q (i x)) (q (j x))) g)).prod) f =
      (J.map (fun x=>∑ y∈H,∑ z∈H,K x y z*μ (i x) y*μ (j x) z)).prod := by
  classical
  let P := fun x=>forestChartPiece C T rank (a x)
  let R := fun x=>forestChartPiece C T rank (b x)
  let S := fun x=>P x∪R x
  let Q := fun x (g : V→X)=>K x (g (i x)) (g (j x))
  have hClosed : ∀ x∈J,∀ v∈S x,∀ w,C.parent v=some w → w∈S x := by
    intro x hx v hv w hp
    rcases mem_union.mp hv with hv|hv
    · exact mem_union_left _ ((forest_chart_piece_valid C H T rank hC (a x)).1 v hv w hp).1
    · exact mem_union_right _ ((forest_chart_piece_valid C H T rank hC (b x)).1 v hv w hp).1
  have hTest : ∀ x∈J,∀ g g',(∀ v∈S x,g v=g' v) → Q x g=Q x g' := by
    intro x hx g g' h
    unfold Q
    rw [h _ (mem_union_left _ (hi x hx)),h _ (mem_union_right _ (hj x hx))]
  dsimp only
  change forestChartIntegrate H (J.flatMap fun x=>(S x).toList)
    (fun g=>(J.map (fun x=>forestChartWeighted C (S x) p (Q x) g)).prod) f = _
  rw [forest_chart_closed_block_product C H p J hJ S Q hDis hClosed hTest f]
  congr 1
  apply List.map_congr_left
  intro x hx
  have hsep : Disjoint (P x) (R x) := disjoint_left.mpr (fun v hv hw=>
    hRoots x hx (((mem_filter.mp hv).2.symm).trans (mem_filter.mp hw).2))
  have hperm : (S x).toList.Perm ((P x).toList++(R x).toList) := by
    apply List.perm_of_nodup_nodup_toFinset_eq (S x).nodup_toList
    · exact List.nodup_append.mpr ⟨(P x).nodup_toList,(R x).nodup_toList,
        fun v hv w hw h => disjoint_left.mp hsep (mem_toList.mp hv) (h.symm ▸ mem_toList.mp hw)⟩
    · simp [S]
  rw [forest_chart_integrate_perm H _ _ hperm]
  have he : forall g,forestChartWeighted C (S x) p (Q x) g =
      Q x g*(∏ v∈P x,C.factor p g v)*(∏ v∈R x,C.factor p g v) := by
    intro g
    unfold forestChartWeighted S
    rw [prod_union hsep]
    ring
  rw [funext he]
  exact forest_chart_two_piece_marginal C H T rank hC p hp μ hμ (a x) (b x) (i x) (j x)
    (hRoots x hx) (hi x hx) (hj x hx) (K x) f hf
end
end JSP960.CriticalQuery.FixedSample
