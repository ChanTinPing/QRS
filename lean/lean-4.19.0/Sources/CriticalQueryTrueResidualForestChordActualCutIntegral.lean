module

public import CriticalQueryTrueResidualForestChordParentProjected
public import CriticalQueryTrueResidualForestChordRelativeIntegral
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
theorem forest_allowed_root_nonempty {X : Type*} {H : Finset X}
    (G : SimpleGraph X) (h : H.Nonempty) : (forestAllowed H G none).Nonempty := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x,mem_filter.mpr ⟨hx,trivial⟩⟩

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem forest_actual_cut_integral_relative (H : Finset X) (G : SimpleGraph X) (D : ℝ)
    (c : ForestShape) (b L : ℕ) (hc : c.maxWidth≤b)
    (T J : Finset (ForestPosition (ForestTop c))) (C : ForestMarkedChart (ForestPosition (ForestTop c)) X)
    (w : ForestPosition (ForestTop c)→List (ForestPosition (ForestTop c)))
    (hC : C.Valid H T (forestPosDepth (ForestTop c)))
    (hTrace : (forestPhysicalMarkedChart H G (ForestTop c)).Traces C H T w)
    (hJ : ∀ i∈J, i∈T ∧ (∃ a,C.parent i=some a) ∧ L≤(w i).length)
    (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hd : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hdeg : ∀ x∈H, |forestHostDegree H (forestAdjMatrix G) x / D-1|≤1/32)
    (hbranch : ∀ t,t.maxWidth≤b+1 → ∀ x∈H,
      |forestBranchPsi H (forestHostStationary H (forestAdjMatrix G))
        (forestHostTransition H (forestAdjMatrix G)) (forestHostField H (forestAdjMatrix G) D) t x-1|≤1/32)
    (ω : ℝ) (hω : 0≤ω) (hω1 : ω≤1) (hω' : 4352*ω≤1)
    (hsmall : 2*(H.card:ℝ)*(4352*ω)^L≤1)
    (Q : (ForestPosition (ForestTop c)→X)→ℝ)
    (Z : List (ForestPosition (ForestTop c))) (hZ : Z.Nodup)
    (hQ : ∀ f : ForestPosition (ForestTop c)→X,(∀ i,f i∈H) → 0≤Q f)
    (f : ForestPosition (ForestTop c)→X) (hf : ∀ i,f i∈H) :
    let A := forestAdjMatrix G
    let π := forestHostStationary H A
    let P := forestHostTransition H A
    let μ := fun i=>forestMarkProb H G (ForestTop c) none i
    let B := C.cut J μ
    let ε := 2*(H.card:ℝ)*(4352*ω)^L
    (∀ g : X→ℝ,forestL2 H π (forestKernelApply H (fun x y=>P x y-π y) g)≤ω*forestL2 H π g) →
    B.Valid H T (forestPosDepth (ForestTop c)) ∧
    (1-ε)^T.card*(forestChartIntegrate H Z (forestChartWeighted B T none Q) f) ≤
      forestChartIntegrate H Z (forestChartWeighted C T none Q) f ∧
    forestChartIntegrate H Z (forestChartWeighted C T none Q) f ≤
      (1+ε)^T.card*(forestChartIntegrate H Z (forestChartWeighted B T none Q) f) := by
  classical
  dsimp only
  intro hOp
  let U := forestChartCompletions H Z f
  have hHost : ∀ g∈U,∀ i,g i∈H := by
    intro g hg i
    have h := (forest_chart_completions_mem H Z f g).mp hg i
    by_cases hi : i∈Z
    · simpa [hi] using h
    · simp only [hi,ite_false] at h
      rw [h]
      exact hf i
  simp only [forest_chart_integrate_eq_sum H Z hZ]
  exact forest_actual_all_long_cut_relative H G D c b L hc T J C w hC hTrace hJ
    hD hN hd hav hdeg hbranch ω hω hω1 hω' hsmall Q U hHost (fun g hg=>hQ g (hHost g hg)) hOp
end
end JSP960.CriticalQuery.FixedSample
