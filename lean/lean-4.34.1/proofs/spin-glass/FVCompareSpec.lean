module

public import FiniteField
@[expose] public section

/-!
# Crossing estimates for arbitrary fixed priors
The coefficients include the inverse temperature.
-/

namespace FVCompare
open MeasureTheory

def Crossing (ν : Measure ℝ) (τ C : ℝ) : Prop :=
  ∀ {U I J : Type} [Fintype U] [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (p : U → ℝ) (s : U → I → ℝ) (t : U → J → ℝ),
    (∀ x, 0 ≤ p x) → (∑ x, p x ≠ 0) →
    (∀ x i, |s x i| = 1) → (∀ x j, |t x j| = 1) →
    ∀ (c : I × J → ℝ) (a b : ℝ), 0 < a → (∀ e, a ≤ c e ∧ c e ≤ b) →
    (∫ g, FiniteField.pair
      (Covariance.law p (fun x => ∑ e : I × J, c e * g e * (s x e.1 * t x e.2)) 1)
      (fun z => max (-(((Fintype.card I : ℝ)⁻¹ * ∑ i, s z.1 i * s z.2 i) *
        ((Fintype.card J : ℝ)⁻¹ * ∑ j, t z.1 j * t z.2 j))) 0)
      ∂Measure.pi (fun _ : I × J => ν)) ≤
    Scales.D (τ * a * Real.sqrt ((Fintype.card I : ℝ) * Fintype.card J)) +
      C * ((Fintype.card I : ℝ) * Fintype.card J) * b^3

end FVCompare
