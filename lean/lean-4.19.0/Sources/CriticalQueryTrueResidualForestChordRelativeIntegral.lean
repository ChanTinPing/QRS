module

public import CriticalQueryTrueResidualForestChordParentMarks
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V X : Type*} [Fintype V] [Fintype X] [DecidableEq V] [DecidableEq X]

/-- A repaired long-link chart integral transfers the same relative
bounds to any nonnegative test. The coordinates outside T are pinned
to a fixed host assignment and need not be averaged. -/
theorem forest_chart_cut_integral_relative (C : ForestMarkedChart V X)
    (H : Finset X) (T J : Finset V) (μ : V→X→ℝ) (p : Option X)
    (L : List V) (hLn : L.Nodup)
    (Q : (V→X)→ℝ) (ε : ℝ) (hε0 : 0≤ε) (hε : ε≤1)
    (hQ : ∀ g : V→X,(∀ i,g i∈H) → 0≤Q g)
    (hC : ∀ g : V→X,(∀ i,g i∈H) → ∀ i∈T,0≤C.factor p g i)
    (hμ : ∀ g : V→X,(∀ i,g i∈H) → ∀ i∈T,i∈J → 0<μ i (g i))
    (hRel : ∀ g : V→X,(∀ i,g i∈H) → ∀ i∈T,i∈J → |C.factor p g i/μ i (g i)-1|≤ε)
    (f : V→X) (hf : ∀ i,f i∈H) :
    let old := forestChartIntegrate H L (forestChartWeighted C T p Q) f
    let new := forestChartIntegrate H L (forestChartWeighted (C.cut J μ) T p Q) f
    (1-ε)^T.card*new ≤ old ∧ old ≤ (1+ε)^T.card*new := by
  dsimp only
  rw [forest_chart_integrate_eq_sum H L hLn,forest_chart_integrate_eq_sum H L hLn]
  let U := forestChartCompletions H L f
  have hHost : ∀ g∈U,∀ i,g i∈H := by
    intro g hg i
    have h := (forest_chart_completions_mem H L f g).mp hg i
    by_cases hi : i∈L
    · simpa [hi] using h
    · simp only [hi,ite_false] at h
      rw [h]
      exact hf i
  exact forest_chart_cut_relative C T J μ p Q U ε hε0 hε
    (fun g hg=>hQ g (hHost g hg)) (fun g hg=>hC g (hHost g hg))
    (fun g hg=>hμ g (hHost g hg)) (fun g hg=>hRel g (hHost g hg))
end
end JSP960.CriticalQuery.FixedSample
