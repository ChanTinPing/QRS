module

public import MetastateSupport
public import Mathlib.MeasureTheory.Measure.Support
@[expose] public section

namespace FVGibbs.Metastate
open MeasureTheory ProbabilityTheory Filter FVExterior BoundaryGap TopologicalSpace
open InfiniteExterior (Ω)
open scoped Topology ENNReal
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {β σ : ℝ} {j : Selection}
  {ρ : ProbabilityMeasure (Ω × State)} {u : ℕ → ℕ}

/-- Every point of the conditional topological support occurs as
a samplewise subsequential limit along the same deterministic sequence.
The Gibbs conclusion is asserted for conditional almost every point. -/
theorem support_cluster (ht : Tendsto (fun n => joint ν β σ j (u n)) atTop (𝓝 ρ)) :
    ∀ᵐ ω ∂μ ν, ∀ p ∈ ((ρ : Measure (Ω × State)).condKernel ω).support, ∃ v : ℕ → ℕ,
      StrictMono v ∧ Tendsto (fun n => plus β σ j (u (v n)) ω) atTop (𝓝 p) := by
  have h := graph_cluster (ν := ν) (u := u) (measurable_plus β σ j) ht
  have hd : μ ν ⊗ₘ (ρ : Measure (Ω × State)).condKernel = (ρ : Measure (Ω × State)) := by
    rw [← first_marginal ht]
    exact Measure.disintegrate _ _
  rw [← hd] at h
  filter_upwards [Measure.ae_ae_of_ae_compProd h] with ω hω
  intro p hp
  have hc : IsClosed {q | MapClusterPt q atTop (fun n => plus β σ j (u n) ω)} :=
    isClosed_setOfPred_clusterPt
  have hh : MapClusterPt p atTop (fun n => plus β σ j (u n) ω) :=
    Measure.support_subset_of_isClosed hc hω hp
  exact hh.tendsto_subseq

end
end FVGibbs.Metastate
