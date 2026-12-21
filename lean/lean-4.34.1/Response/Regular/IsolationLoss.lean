module

public import Response.Regular.ResidualTransfer
public import Response.Regular.ResidualIsolated
@[expose] public section

open Finset Real Filter Topology Equiv Response.ER.Profile Response.ER.Warning
open scoped Classical
noncomputable section
namespace Response.Regular.Residual

def enough {S V C : Type} (G : Net S V) (m : S → Option C)
    (h : V → Option C) (b : ℕ) :=
  ∃ D : Finset V, b ≤ D.card ∧ (∀ v ∈ D, h v = none) ∧ ∀ i, G.residual m i → G.src i ∉ D

theorem isolation_loss (C : ℝ) {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 0.001) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, ∀ p : ℝ, |(n:ℝ)-2*k*log k| ≤ C*log k →
      p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) →
      ∀ g : FixedInput (Fin k) n p, ∀ η, exp η-1 ≤ δ/2 →
      ∀ᶠ N : ℕ in atTop,
      ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        (P : StarProfile V E g η) (φ : E × Bool ≃ V × Fin (n+1)), Fintype.card V = N →
        testedMean φ (typeSet V P.t) (fun σ m h =>
          ¬ enough (groupedNet φ σ) m h (isolatedFloor k N)) ≤
          (4000*k/N) * testedMean φ (typeSet V P.t) (fun _ _ _ => True) := by
  filter_upwards [isolated_bound C hd hu] with k w
  intro n p win input g η small
  filter_upwards [w n p win input g η small] with N u
  intro V E _ _ _ _ P φ card
  refine transfer φ _ (fun _ h => P.live h) _ ?_
  intro x hx
  refine le_trans ?_ (u P φ x card hx)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro σ h
  simp only [mem_filter] at h
  obtain ⟨e,fail⟩ := h
  exact mem_filter.mpr ⟨e,lt_of_not_ge (fun ge =>
    fail ⟨isolated φ σ x,ge,isolated_valid φ σ x⟩)⟩

end Response.Regular.Residual
