module

public import CriticalQueryTrueResidualForestChordLeadingRelative
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {I X : Type*} [DecidableEq I] [Fintype X] [DecidableEq X]

/-- Leading disjoint-cut witnesses: the full tested adjacency integral
equals p^m up to the uniform signed one-edge relative error, with no
loss from the probability being small. -/
theorem forest_actual_cut_pair_product_physical_relative (H : Finset X) (G : SimpleGraph X)
    (c : ForestShape) (bnd : ℕ) (hc : c.maxWidth≤bnd)
    (T Z : Finset (ForestPosition (ForestTop c)))
    (C : ForestMarkedChart (ForestPosition (ForestTop c)) X)
    (w : ForestPosition (ForestTop c)→List (ForestPosition (ForestTop c)))
    (hC : C.Valid H T (forestPosDepth (ForestTop c)))
    (hTrace : (forestPhysicalMarkedChart H G (ForestTop c)).Traces C H T w)
    (hne : H.Nonempty) (hH : ∀ x∈H,(forestAllowed H G (some x)).Nonempty)
    (J : List I) (hJ : J.Nodup) (a b i j : I→ForestPosition (ForestTop c))
    (hRoots : ∀ x∈J,a x≠b x)
    (hi : ∀ x∈J,i x∈forestChartPiece (C.cut Z (fun k=>forestMarkProb H G (ForestTop c) none k)) T (forestPosDepth (ForestTop c)) (a x))
    (hj : ∀ x∈J,j x∈forestChartPiece (C.cut Z (fun k=>forestMarkProb H G (ForestTop c) none k)) T (forestPosDepth (ForestTop c)) (b x))
    (hDis : let D := C.cut Z (fun k=>forestMarkProb H G (ForestTop c) none k)
      let P := forestChartPiece D T (forestPosDepth (ForestTop c))
      ∀ x∈J,∀ y∈J,x≠y → Disjoint (P (a x)∪P (b x)) (P (a y)∪P (b y)))
    (D η U T₀ d M ω : ℝ) (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hU : 0≤U) (hM : 0≤M) (hT : 0≤T₀) (hd0 : 0≤d)
    (hBudget : η+(bnd+1:ℕ)*U≤T₀) (hSmall : T₀+Real.exp T₀*T₀^2≤1/2)
    (hd : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hdeg : ∀ x∈H, |forestHostDegree H (forestAdjMatrix G) x / D-1|≤1/32)
    (hω : 0≤ω)
    (hSpec : let A := forestAdjMatrix G
      let π := forestHostStationary H A
      let P := forestHostTransition H A
      ∀ h : X→ℝ,forestL2 H π (forestKernelApply H (fun x y=>P x y-π y) h)≤ω*forestL2 H π h)
    (hφ : ∀ t,t.maxWidth≤bnd+1 → ∀ x∈H,
      |forestHostField H (forestAdjMatrix G) D t x-1|≤η)
    (hφL : ∀ t,t.maxWidth≤bnd+1 →
      forestL2 H (fun _=>1/(H.card:ℝ)) (fun x=>forestHostField H (forestAdjMatrix G) D t x-1)≤d)
    (hMsg : ∀ t,t.maxWidth≤bnd+1 → ∀ x∈H,
      |forestBranchMessage H (forestHostStationary H (forestAdjMatrix G))
        (forestHostTransition H (forestAdjMatrix G)) (forestHostField H (forestAdjMatrix G) D) t x|≤U)
    (hMsgL : ∀ t,t.maxWidth≤bnd+1 →
      forestL2 H (fun _=>1/(H.card:ℝ)) (forestBranchMessage H (forestHostStationary H (forestAdjMatrix G))
        (forestHostTransition H (forestAdjMatrix G)) (forestHostField H (forestAdjMatrix G) D) t)≤M)
    (f : ForestPosition (ForestTop c)→X) (hf : ∀ k,f k∈H) :
    let μ := fun k=>forestMarkProb H G (ForestTop c) none k
    let B := C.cut Z μ
    let p := D/(H.card:ℝ)
    let r := 2*(1+Real.exp T₀*T₀)*(d+(bnd+1:ℕ)*M)
    let s := forestL2 H (fun _=>1/(H.card:ℝ)) (fun x=>forestHostDegree H (forestAdjMatrix G) x/D-1)
    let E := (J.length:ℝ)*(2*s*r+s^2*r^2+4*ω*r^2)
    |forestChartIntegrate H T.toList (forestChartWeighted B T none
      (fun g=>(J.map (fun x=>forestAdjMatrix G (g (i x)) (g (j x)))).prod)) f-p^J.length|
      ≤ p^J.length*(E+Real.exp E*E^2) := by
  dsimp only
  apply forest_actual_cut_pair_product_relative H G (ForestTop c) T Z C w hC hTrace
    hne hH J hJ a b i j _ _ (div_pos hD hN) hRoots hi hj hDis _ f hf
  dsimp only
  intro x hx
  exact forest_independent_actual_marks_relative H G D c c bnd (i x) (j x)
    hc hc η U T₀ d M hU hM hT hd0 hBudget hSmall hD hN hd hav hdeg ω hω hSpec hφ hφL hMsg hMsgL
end
end JSP960.CriticalQuery.FixedSample
