module

public import Response.Regular.ResidualStable
public import Response.Regular.ResidualProfileLight
public import Response.Regular.ResidualTransfer
@[expose] public section

open Finset Equiv Real Filter Topology Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.Residual

def constant (k n : ℕ) (p η : ℝ) :=
  1 + ((n:ℝ)+1)*k * (2+4/B k n p η)

theorem block_loss (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, ∀ p : ℝ, |(n:ℝ)-2*k*log k| ≤ C*log k →
      p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) →
      ∀ g : FixedInput (Fin k) n p, ∀ η, η ≤ 1 →
      ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        (P : StarProfile V E g η) (φ : E × Bool ≃ V × Fin (n+1)) {s : ℝ},
        0 < Fintype.card V → 0 < s →
        testedMean φ (typeSet V P.t) (fun σ m _ =>
          ¬ smallBlocks (groupedNet φ σ) m s) ≤
          (constant k n p η * Fintype.card V / s) * testedMean φ (typeSet V P.t)
            (fun _ _ _ => True) := by
  filter_upwards [weight_scales C] with k w
  intro n p win input g η small V E _ _ _ _ P φ s pos hs
  have eq := g.equation
  rw [Fintype.card_fin] at eq
  obtain ⟨hp,scale⟩ := w n p win ⟨input,eq⟩
  refine transfer φ _ (fun _ h => P.live h) _ ?_
  intro x hx
  have l := profile_light P hx φ pos small hp scale
  have z := total_size x
  have t := wild_floor P hx φ
  rw [Fintype.card_fin] at z t
  have h := (self φ x).block_tail Prod.fst (join x) (size_one (P.live hx)) l
    (floor_pos g η) t z hs
  refine le_trans ?_ (h.trans_eq (by unfold constant; ring))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro σ hσ
  simp only [mem_filter] at hσ
  obtain ⟨e,fail⟩ := hσ
  exact mem_filter.mpr ⟨e,lt_of_not_ge (fun ge =>
    fail ⟨labels φ σ x,compatible (P.live hx) (mem_filter.mp e).2,ge⟩)⟩

end Response.Regular.Residual
