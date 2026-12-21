module

public import SpinChain
@[expose] public section

/-!
# Interfaces for the terminal interval and fixed-volume estimates
-/

namespace FVTerminal
open MeasureTheory SpinChain FiniteField ChainOrder
noncomputable section

def Terminal (ν : Measure ℝ) (C : ℝ) : Prop :=
  ∀ {L s n : ℕ} {β σ : ℝ}, 0 < n → s+n ≤ L → 0 < β → 0 ≤ σ →
    ∀ (periodic : Bool) (p : Spin L → ℝ), (∀ x, 0 ≤ p x) → (∑ x, p x ≠ 0) →
      1 - (∫ g, pair (Covariance.law p (energy periodic σ g) β)
        (fun w => |meanOn (site w) s n|) ∂Measure.pi (fun _ : Edge L => ν)) ≤
          C * ((n:ℝ)^(-(1/2:ℝ)) + β⁻¹ * (n:ℝ)^(σ-1/2))

def Atomless (ν : Measure ℝ) : Prop :=
  ∀ {σ : ℝ}, 0 ≤ σ → ∀ {L : ℕ}, 0 < L → ∀ {ε : ℝ}, 0 < ε →
    ∃ B : ℝ, ∀ β ≥ B, ∀ (periodic : Bool) (p : Spin L → ℝ),
      (∀ x, 0 ≤ p x) → (∑ x, p x ≠ 0) →
        1 - (∫ g, pair (Covariance.law p (energy periodic σ g) β)
          (fun w => overlap w ^ 2) ∂Measure.pi (fun _ : Edge L => ν)) ≤ ε

end
end FVTerminal
