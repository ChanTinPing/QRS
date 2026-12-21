module

public import SpinChain
@[expose] public section

/-!
# Finite-volume input for the infinite chain

For a fixed inverse temperature the lower bound is uniform over the
weights on spin configurations and all sufficiently long free intervals.
-/

namespace FVExterior
open MeasureTheory SpinChain FiniteField

def Large (ν : Measure ℝ) (σ β : ℝ) : Prop :=
  ∃ N : ℕ, ∀ L : ℕ, N ≤ L → 0 < L → ∀ p : Spin L → ℝ,
    (∀ x, 0 ≤ p x) → (∑ x, p x ≠ 0) →
    1 - (∫ g, pair (Covariance.law p (energy false σ g) β)
      (fun z => overlap z ^ 2) ∂Measure.pi (fun _ : Edge L => ν)) ≤ 1/8

end FVExterior
