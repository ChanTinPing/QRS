module

public import RegularCyclicMean
@[expose] public section

/-! A histogram-tilted ensemble with viable, light stars on its support
inherits the forbidden cycle length bound from the actual pairing law. -/
open Filter Finset Response.ER.Profile
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit.Ensemble

open Marked Planted SelfClass Residual

theorem length_of_density {d k : ℕ} (E : Ensemble) {l : Filter ℕ}
    (τ : (n : ℕ) → socket n (d+1) → socket n (d+1))
    (project : (n : ℕ) → E.Sample n → Config (d+1) n)
    (tape : (n : ℕ) → E.Sample n → StarTape (Fin n) (Fin k) (d+1))
    (tilt : ℕ → (Word k (d+1) → ℕ) → ℝ)
    (matching : ∀ᶠ n in l, Function.Involutive (τ n) ∧ ∀ s, τ n s ≠ s)
    (weight_eq : ∀ᶠ n in l, ∃ equiv : Planted.Sample (Word k (d+1)) n (d+1) ≃ E.Sample n,
      ∀ ω, E.weight n (equiv ω) = density (τ n) Prod.swap wordLabel (tilt n) ω ∧
        tape n (equiv ω) = ω.1 ∧ project n (equiv ω) = ω.2)
    (nn : ∀ᶠ n in l, ∀ t, 0 ≤ tilt n t)
    (support : ∀ᶠ n in l, ∀ x : StarTape (Fin n) (Fin k) (d+1),
      tilt n (histogram x) ≠ 0 → viable x ∧ Light Prod.fst (join x) (wilds x) (size x))
    (hr : records E τ project (readBan E tape (menuRule k (d+1))))
    {C₀ : ℝ} {err : ℕ → ℝ} (he : Tendsto err l (𝓝 0))
    (hmass : ∀ᶠ n in l, (∑ ω, E.weight n ω) ≤ C₀)
    (hloss : ∀ᶠ n in l,
      (∑ ω, if (∀ i, E.count n ω i = 0) ∧ ¬E.keep n ω then E.weight n ω else 0) ≤ err n) :
    E.LengthBound l := by
  have valid : ∀ᶠ n in l, ∀ ω, 0 < E.weight n ω →
      viable (tape n ω) ∧ agrees (tape n ω) (mate (τ n) (project n ω)) := by
    filter_upwards [weight_eq, support] with n eq sup ω pos
    obtain ⟨f, hf⟩ := eq
    obtain ⟨s, rfl⟩ := f.surjective ω
    obtain ⟨w, t, p⟩ := hf s
    rw [w] at pos
    rw [t, p]
    exact density_valid (τ n) (tilt n) (fun x hx => (sup x hx).1) s pos
  have budget : ∀ᶠ n in l, (∑ ω, E.weight n ω *
      cyclicCount (tape n ω) (mate (τ n) (project n ω))) ≤ cyclicConstant k d * C₀ := by
    filter_upwards [matching, weight_eq, nn, support, hmass] with n hn eq hnn sup mass
    obtain ⟨f, hf⟩ := eq
    rw [← f.sum_comp] at mass ⊢
    simp only [fun s => (hf s).1, fun s => (hf s).2.1, fun s => (hf s).2.2] at mass ⊢
    refine (cyclic_density_bound_of_fixed_point_free (τ n) hn.1 hn.2 (tilt n) hnn sup).trans ?_
    exact mul_le_mul_of_nonneg_left mass (by unfold cyclicConstant; positivity)
  exact E.length_of_cyclic_budget τ project tape (matching.mono fun _ h => h.1)
    valid hr he hmass budget hloss

end Response.Regular.PairingLimit.Ensemble
