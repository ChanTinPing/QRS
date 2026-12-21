module

public import BoundaryGap
public import InfiniteExterior
@[expose] public section

/-!
# A fixed-site test along deterministic nested intervals

A projection supplies the internal couplings and the exterior fields
on one interval. The proof uses the same underlying sample for both
boundary conditions and all volumes.
-/

namespace WeakUniqueness

open MeasureTheory Filter Real FiniteField ChainBoundary BoundaryGap
open scoped Topology
noncomputable section

variable {S : Type} {σ : ℝ}

abbrev Project (S : Type) := (L : ℕ) → ℤ → ℝ → S → Draw L

/-- The left endpoint is minus the chosen site's local index, so the
site tested at every scale is the integer zero. -/
def originMag (P : Project S) (β σ : ℝ) (j : Selection) (outside : ℝ)
    (n : ℕ) (ω : S) : ℝ :=
  mag β σ (fun _ => outside) (j n)
    (P (BoundaryGap.size n) (left j n) σ ω)

def contrast (P : Project S) (β σ : ℝ) (j : Selection) (n : ℕ) (ω : S) :=
  originMag P β σ j 1 n ω - originMag P β σ j (-1) n ω

variable [MeasurableSpace S]

def Separation (ν : Measure S) (P : Project S) (β σ : ℝ) : Prop :=
  ∃ j : Selection, Middle j ∧ Monotone (block j) ∧
    (∀ x : ℤ, ∃ N, ∀ n ≥ N, x ∈ block j n) ∧
    (∀ n, left j n + (j n).val = 0) ∧
    (∀ n, 2 ≤ ∫ ω, contrast P β σ j n ω ^ 2 ∂ν) ∧
    (¬ TendstoInMeasure ν (contrast P β σ j) atTop (fun _ => 0)) ∧
    (¬ ∀ᵐ ω ∂ν, Tendsto (fun n => contrast P β σ j n ω) atTop (𝓝 0)) ∧
    (¬ ∀ᵐ ω ∂ν, ∃ m : ℝ,
      Tendsto (fun n => originMag P β σ j 1 n ω) atTop (𝓝 m) ∧
      Tendsto (fun n => originMag P β σ j (-1) n ω) atTop (𝓝 m))

/-- Transfer the first-moment test on spin and the second-moment bound
on its boundary discrepancy. Any joint distribution with the computed
one-volume marginals is enough. -/
theorem of_marginals (H : Positive) (hσ : 1/2 < σ) (hu : σ < 1)
    {ν : Measure S} [IsProbabilityMeasure ν] {P : Project S}
    (hm : ∀ L z, Measurable (P L z σ))
    (hl : ∀ L z, ν.map (P L z σ) = marginal L σ) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, Separation ν P β σ := by
  obtain ⟨β₀, hs⟩ := BoundaryGap.selection H hσ hu
  refine ⟨β₀, ?_⟩
  intro β hb
  obtain ⟨j, hj, hg⟩ := hs β hb
  have hf (n : ℕ) : Measurable (contrast P β σ j n) :=
    (measurable_difference β σ (j n)).comp (hm _ (left j n))
  have hbound (n : ℕ) (ω : S) : |contrast P β σ j n ω| ≤ 2 :=
    abs_difference β σ (j n) _
  have he (n : ℕ) : 2 ≤ ∫ ω, contrast P β σ j n ω ^ 2 ∂ν := by
    have ht := transfer (hm (BoundaryGap.size n) (left j n)).aemeasurable
      (hl _ _) β (j n)
    exact (hg n).2.trans_eq ht.symm
  have hprob := no_convergence hf hbound he
  have hae : ¬ ∀ᵐ ω ∂ν, Tendsto (fun n => contrast P β σ j n ω) atTop (𝓝 0) :=
    fun h => hprob (tendstoInMeasure_of_tendsto_ae (fun n => (hf n).aestronglyMeasurable) h)
  refine ⟨j, hj, nested hj, exhaust hj, at_origin j, he, hprob, hae, ?_⟩
  intro h
  apply hae
  filter_upwards [h] with ω hω
  obtain ⟨m, hm₁, hm₂⟩ := hω
  simpa only [contrast, sub_self] using hm₁.sub hm₂

/-- The internal couplings and exterior fields are projections of a
single, countably infinite product of standard Gaussian coordinates. -/
theorem gap (H : Positive) (hσ : 1/2 < σ) (hu : σ < 1) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, Separation InfiniteExterior.μ InfiniteExterior.project β σ :=
  of_marginals H hσ hu (fun L z => InfiniteExterior.measurable_project L z σ)
    (fun L z => InfiniteExterior.project_law L z hσ)

end

end WeakUniqueness
