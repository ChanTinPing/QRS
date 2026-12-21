module

public import CriticalQueryTrueResidualForestChordHomTestProjection
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {I X : Type*} [DecidableEq I] [DecidableEq X]

/-- Leading disjoint-cut witnesses: the full tested adjacency integral
equals p^m up to the uniform signed one-edge relative error, with no
loss from the probability being small. -/
theorem forest_actual_cut_pair_product_relative (H : Finset X) (G : SimpleGraph X)
    (t : ForestShape) (T Z : Finset (ForestPosition t))
    (C : ForestMarkedChart (ForestPosition t) X)
    (w : ForestPosition t→List (ForestPosition t))
    (hC : C.Valid H T (forestPosDepth t))
    (hTrace : (forestPhysicalMarkedChart H G t).Traces C H T w)
    (hne : H.Nonempty) (hH : ∀ x∈H,(forestAllowed H G (some x)).Nonempty)
    (J : List I) (hJ : J.Nodup) (a b i j : I→ForestPosition t)
    (p η : ℝ) (hp : 0<p)
    (hRoots : ∀ x∈J,a x≠b x)
    (hi : ∀ x∈J,i x∈forestChartPiece (C.cut Z (fun k=>forestMarkProb H G t none k)) T (forestPosDepth t) (a x))
    (hj : ∀ x∈J,j x∈forestChartPiece (C.cut Z (fun k=>forestMarkProb H G t none k)) T (forestPosDepth t) (b x))
    (hDis : let D := C.cut Z (fun k=>forestMarkProb H G t none k)
      let P := forestChartPiece D T (forestPosDepth t)
      ∀ x∈J,∀ y∈J,x≠y → Disjoint (P (a x)∪P (b x)) (P (a y)∪P (b y)))
    (hRel : let μ := fun k=>forestMarkProb H G t none k
      ∀ x∈J, |((∑ y∈H,∑ z∈H,μ (i x) y*μ (j x) z*forestAdjMatrix G y z)/p)-1|≤η)
    (f : ForestPosition t→X) (hf : ∀ k,f k∈H) :
    let μ := fun k=>forestMarkProb H G t none k
    let B := C.cut Z μ
    let E := (J.length:ℝ)*η
    |forestChartIntegrate H T.toList (forestChartWeighted B T none
      (fun g=>(J.map (fun x=>forestAdjMatrix G (g (i x)) (g (j x)))).prod)) f-p^J.length|
      ≤ p^J.length*(E+Real.exp E*E^2) := by
  classical
  dsimp only
  let μ := fun k=>forestMarkProb H G t none k
  let q := fun x=>∑ y∈H,∑ z∈H,μ (i x) y*μ (j x) z*forestAdjMatrix G y z
  have hQ : (fun x=>∑ y∈H,∑ z∈H,forestAdjMatrix G y z*μ (i x) y*μ (j x) z)=q := by
    funext x
    apply sum_congr rfl
    intro y hy
    apply sum_congr rfl
    intro z hz
    ring
  rw [forest_actual_cut_full_disjoint_pairs H G t T Z C w hC hTrace hne hH J hJ a b i j
    (fun _=>forestAdjMatrix G) hRoots hi hj hDis f hf,hQ]
  have hd : ∀ x∈J.toFinset, |q x-p|≤p*η := by
    intro x hx
    have h := hRel x (List.mem_toFinset.mp hx)
    change |q x/p-1|≤η at h
    rw [show q x/p-1=(q x-p)/p from by field_simp,abs_div,abs_of_pos hp,div_le_iff₀ hp] at h
    exact mul_comm η p ▸ h
  rw [←List.prod_toFinset _ hJ]
  simpa only [List.toFinset_card_of_nodup hJ] using
    forest_chord_disjoint_product_relative J.toFinset p q η hp hd
end
end JSP960.CriticalQuery.FixedSample
