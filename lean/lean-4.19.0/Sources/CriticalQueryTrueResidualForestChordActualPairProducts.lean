module

public import CriticalQueryTrueResidualForestChordFullPairProducts
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {I X : Type*} [DecidableEq I] [DecidableEq X]

/-- Actual uniform-hom mark marginals on all independent long-cut pieces. -/
theorem forest_actual_cut_full_disjoint_pairs (H : Finset X) (G : SimpleGraph X)
    (t : ForestShape) (T Z : Finset (ForestPosition t))
    (C : ForestMarkedChart (ForestPosition t) X)
    (w : ForestPosition t→List (ForestPosition t))
    (hC : C.Valid H T (forestPosDepth t))
    (hTrace : (forestPhysicalMarkedChart H G t).Traces C H T w)
    (hne : H.Nonempty) (hH : ∀ x∈H,(forestAllowed H G (some x)).Nonempty)
    (J : List I) (hJ : J.Nodup) (a b i j : I→ForestPosition t) (K : I→X→X→ℝ)
    (hRoots : ∀ x∈J,a x≠b x)
    (hi : ∀ x∈J,i x∈forestChartPiece (C.cut Z (fun k=>forestMarkProb H G t none k)) T (forestPosDepth t) (a x))
    (hj : ∀ x∈J,j x∈forestChartPiece (C.cut Z (fun k=>forestMarkProb H G t none k)) T (forestPosDepth t) (b x))
    (hDis : ∀ x∈J,∀ y∈J,x≠y →
      Disjoint (forestChartPiece (C.cut Z (fun k=>forestMarkProb H G t none k)) T (forestPosDepth t) (a x)∪forestChartPiece (C.cut Z (fun k=>forestMarkProb H G t none k)) T (forestPosDepth t) (b x))
        (forestChartPiece (C.cut Z (fun k=>forestMarkProb H G t none k)) T (forestPosDepth t) (a y)∪forestChartPiece (C.cut Z (fun k=>forestMarkProb H G t none k)) T (forestPosDepth t) (b y)))
    (f : ForestPosition t→X) (hf : ∀ k,f k∈H) :
    let μ := fun i=>forestMarkProb H G t none i
    forestChartIntegrate H T.toList
      (forestChartWeighted (C.cut Z μ) T none (fun g=>(J.map (fun x=>K x (g (i x)) (g (j x)))).prod)) f =
      (J.map (fun x=>∑ y∈H,∑ z∈H,K x y z*μ (i x) y*μ (j x) z)).prod := by
  classical
  let μ := fun i=>forestMarkProb H G t none i
  let B := C.cut Z μ
  have hP : (forestAllowed H G none).Nonempty := by exact forest_allowed_root_nonempty _ hne
  have hPos := forest_labelings_pos_of_allowed H G hH t none hP
  have hμ : ∀ i∈T,i∈Z → ∑ x∈H,μ i x=1 :=
    fun i _ _=>forest_mark_sum_one H G t none i hPos
  have hV := forest_chart_cut_valid C H T Z μ (forestPosDepth t) hC hμ
  have hM : B.Marginals H T none μ := by
    intro i hi y hy
    let root := forestChartRoot B (forestPosDepth t) i
    have hp : i∈forestChartPiece B T (forestPosDepth t) root := mem_filter.mpr ⟨hi,rfl⟩
    exact forest_actual_cut_piece_marginals H G t T Z C w hTrace hne hH root i hp y hy
  exact forest_chart_full_disjoint_pairs B H T (forestPosDepth t) hV none trivial μ hM
    J hJ a b i j K hRoots hi hj hDis f hf
end
end JSP960.CriticalQuery.FixedSample
