module

public import Response.SAT.GCore
@[expose] public section
open MeasureTheory
noncomputable section
namespace Response.SAT.Frame
open Barrier Barrier.Trial
variable {ρ : ER.Law} {w : Domain → ℝ} {Ω : Type} [MeasurableSpace Ω]
  {μ : Measure Ω} {J : Domain → Ω → Domain} {p : Domain → Ω → ℝ}
  {L : Domain → Domain → ℝ}

theorem finite_bound (hr : Regular ρ) (g : Gauge w) (hs : ∀ i j, L i j = L j i)
    (ht : Transport μ (K ρ w) L p J) (x : Trial Domain) :
    form L x x ≤ form (K ρ w) x x := by
  have hn : 0 ≤ total ρ :=
    (axis_bounds hr (show (0:ℝ) ∈ Set.Ico (0:ℝ) 1 by simp)).1.trans
      (axis_bounds hr (show (0:ℝ) ∈ Set.Ico (0:ℝ) 1 by simp)).2
  have hk (i j : Domain) : |K ρ w i j| ≤ 2*total ρ+1 :=
    (core_bound hr g i j).trans (by linarith)
  exact Barrier.compare (w := rowWt ρ) (f := basis w) (B := 2*total ρ+1) (by positivity) hk (ht.bounded hk (by positivity))
    (core_sym _ _) hs (fun z => by
      unfold rowWt
      exact mul_nonneg (by unfold size; positivity) (Disk.Geo.moment_nn ρ (z.2+1))) (core_series hr w) (ht.row hk) x
end Response.SAT.Frame
#print axioms Response.SAT.Frame.finite_bound
