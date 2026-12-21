module

public import CriticalQueryTrueResidualForestChordDropInactive
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type*} [DecidableEq I] [DecidableEq V]

/-- Pair tests on different sets of cut pieces factor exactly into
their real one-label marginals. The row plan may test adjacency,
aliasing, or any other finitely supported pair weight. -/
theorem forest_chart_full_disjoint_pairs (C : ForestMarkedChart V X)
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
    forestChartIntegrate H T.toList
      (forestChartWeighted C T p (fun g=>(J.map (fun x=>K x (g (i x)) (g (j x)))).prod)) f =
      (J.map (fun x=>∑ y∈H,∑ z∈H,K x y z*μ (i x) y*μ (j x) z)).prod := by
  classical
  let S := fun x=>forestChartPiece C T rank (a x)∪forestChartPiece C T rank (b x)
  let U := J.toFinset.biUnion S
  let Q := fun g : V→X=>(J.map (fun x=>K x (g (i x)) (g (j x)))).prod
  have hSupp : ∀ g g' : V→X,(∀ v∈U,g v=g' v) → Q g=Q g' := by
    intro g g' he
    unfold Q
    congr 1
    apply List.map_congr_left
    intro x hx
    have hx' : x∈J.toFinset := List.mem_toFinset.mpr hx
    rw [he _ (mem_biUnion.mpr ⟨x,hx',mem_union_left _ (hi x hx)⟩),
      he _ (mem_biUnion.mpr ⟨x,hx',mem_union_right _ (hj x hx)⟩)]
  change forestChartIntegrate H T.toList (forestChartWeighted C T p Q) f=_
  rw [forest_chart_drop_unused_pieces C H T rank hC p hp J hJ a b Q hDis hSupp f hf]
  have hF : forestChartWeighted C U p Q =
      (fun g=>(J.map (fun x=>forestChartWeighted C (S x) p
        (fun q=>K x (q (i x)) (q (j x))) g)).prod) := by
    funext g
    unfold forestChartWeighted Q U
    simp only [←List.prod_toFinset _ hJ]
    rw [prod_biUnion (fun x hx y hy h=>hDis x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) h),prod_mul_distrib]
  rw [hF]
  exact forest_chart_disjoint_pair_tests C H T rank hC p hp μ hμ J hJ a b i j K hRoots hi hj hDis f hf
end
end JSP960.CriticalQuery.FixedSample
