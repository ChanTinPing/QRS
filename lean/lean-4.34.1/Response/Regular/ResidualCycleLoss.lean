module

public import Response.Regular.ResidualCycles
public import Response.Regular.ResidualProfileLight
public import Response.Regular.ResidualTransfer
@[expose] public section

open Finset Equiv Real Filter Topology Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.Residual

theorem cycle_loss (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, ∀ p : ℝ, |(n:ℝ)-2*k*log k| ≤ C*log k →
      p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) →
      ∀ g : FixedInput (Fin k) n p, ∀ η, η ≤ 1 →
      ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        (P : StarProfile V E g η) (φ : E × Bool ≃ V × Fin (n+1)) {J : ℕ},
        0 < Fintype.card V → 0 < J →
        testedMean φ (typeSet V P.t) (fun σ m _ =>
          misses (groupedNet φ σ) m J) ≤
          ((k:ℝ) * (4*((n:ℝ)+1)+4)/J) * testedMean φ (typeSet V P.t)
            (fun _ _ _ => True) := by
  filter_upwards [weight_scales C] with k w
  intro n p win input g η small V E _ _ _ _ P φ J pos hs
  have eq := g.equation
  rw [Fintype.card_fin] at eq
  obtain ⟨hp,scale⟩ := w n p win ⟨input,eq⟩
  refine transfer φ _ (fun _ h => P.live h) _ ?_
  intro x hx
  have l := profile_light P hx φ pos small hp scale
  simpa only [Fintype.card_fin] using cycle_bound φ x (P.live hx) l hs

end Response.Regular.Residual
