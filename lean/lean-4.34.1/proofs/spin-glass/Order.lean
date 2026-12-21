module

public import SpinChain
public import FinitePositivity
@[expose] public section

/-!
# Uniform overlap order with Gaussian disorder

The estimates below have no hypotheses on Gaussian interpolation, field
positivity, scale partitions, or the distributions of the spin replicas.
-/

namespace SpinChain
open MeasureTheory FiniteField
noncomputable section

/-- Uniformly over both distances, every positive length and every fixed
nonnegative nonzero choice of spin weights, the two observables approach
one as the inverse temperature tends to infinity. -/
theorem order_all {σ ε : ℝ} (hσ : 0 ≤ σ) (hu : σ < 1) (he : 0 < ε) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (L : ℕ), 0 < L → ∀ (periodic : Bool) (p : Spin L → ℝ),
      (∀ x, 0 ≤ p x) → (∑ x, p x ≠ 0) →
      1 - ε < expect periodic β σ p (fun w => |overlap w|) ∧
      expect periodic β σ p (fun w => |overlap w|) ≤ 1 ∧
      1 - ε < expect periodic β σ p (fun w => overlap w ^ 2) ∧
      expect periodic β σ p (fun w => overlap w ^ 2) ≤ 1 :=
  uniform_order LocalField.positive hσ hu he

/-- The zero-field specialization of the preceding theorem, written
using the sum over unordered pairs in the Hamiltonian. -/
theorem order {σ ε : ℝ} (hσ : 1/2 < σ) (hu : σ < 1) (he : 0 < ε) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (L : ℕ), 0 < L → ∀ periodic : Bool,
      let gibbs := fun g : Edge L → ℝ => Covariance.law (fun _ => 1) (energy periodic σ g) β
      let ab := ∫ g, pair (gibbs g) (fun w => |overlap w|) ∂std (Edge L)
      let sq := ∫ g, pair (gibbs g) (fun w => overlap w ^ 2) ∂std (Edge L)
      1 - ε < ab ∧ ab ≤ 1 ∧ 1 - ε < sq ∧ sq ≤ 1 := by
  obtain ⟨β₀, h⟩ := order_all (by linarith : 0 ≤ σ) hu he
  refine ⟨β₀, ?_⟩
  intro β hb L hL periodic
  have hp : ∑ _ : Spin L, (1 : ℝ) ≠ 0 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
    exact_mod_cast (Fintype.card_pos (α := Spin L)).ne'
  have hh := h β hb L hL periodic (fun _ => 1) (fun _ => zero_le_one) hp
  simp only [expect_energy] at hh
  exact hh

end
end SpinChain
