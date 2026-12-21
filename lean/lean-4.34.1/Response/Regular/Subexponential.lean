module

public import Response.Regular.LowRoot
public import Response.Regular.LowColourable
@[expose] public section

open Real Filter Topology Equiv
open scoped Classical
noncomputable section
namespace Response.Regular

theorem subexponential_colourability :
    ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, 3 ≤ d → MiddleBand k d →
      (∃ p : ℝ, warningRoot k d p ∧ q p k ^ d < Z p k d ^ 2) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
        ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
          (φ : E × Bool ≃ V × Fin d), Fintype.card V = N →
          exp (-(N*ε)) ≤ permAvg (fun σ => if ∃ a : V → Fin k, ∀ e : E,
            a (φ (σ (e,false))).1 ≠ a (φ (σ (e,true))).1 then 1 else 0) := by
  let δ : ℝ := min (1/10^24) (0.05/(100*exp 2))
  have hd : 0 < δ := by unfold δ; positivity
  have sm : δ ≤ 1/10^24 := min_le_left _ _
  have small : 5*δ ≤ 1/10^22 := by linarith
  have ht : 100*exp 2*δ ≤ 0.05 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  filter_upwards [Low.colourable_of hd (by linarith) ht small,eventually_ge_atTop (3:ℕ)]
    with k result hk
  rintro (_|n) big win ⟨p,w,sign⟩
  · omega
  · exact result n win p w.1 (Low.from_root hk w) (((rate_sign hk w).1).mp sign).le

end Response.Regular
