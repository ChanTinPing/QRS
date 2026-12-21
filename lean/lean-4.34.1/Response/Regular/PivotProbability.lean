module

public import Response.Regular.PivotFactorial
public import Response.Regular.PivotDiagonal
@[expose] public section

open Finset Equiv Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.Pivot

variable {A C V E : Type} [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E]
    [Fintype A] [DecidableEq A] {n : ℕ}

def proportion (τ : A → A) (w : E × Bool → A) :=
  if ∀ a, histogram w a = histogram w (τ a) then
    ((Fintype.card E).factorial:ℝ) * (∏ a, ((histogram w a).factorial:ℝ)) *
      (∏ b, (histogram (label τ) b:ℝ) ^ classCounts τ w b) /
    (((Fintype.card (E × Bool)).factorial:ℝ) * ∏ b, ((classCounts τ w b).factorial:ℝ))
  else 0

theorem probability {τ : A → A} (inv : Function.Involutive τ) (w : E × Bool → A)
    (z : A) (only : ∀ a, τ a = a → a ≠ z → histogram w a = 0) :
    matching τ w = proportion τ w := by
  unfold proportion
  split
  next h => exact factorial_ratio inv w h z only
  next h =>
    by_contra g
    obtain ⟨v,e⟩ := matching_witness τ w g
    apply h
    intro a
    rw [e,dup_hist _ inv,dup_hist _ inv,inv a,add_comm]

theorem single_probability (φ : E × Bool ≃ V × Fin (n+1)) (x : V → GoodWord C (n+1)) :
    let w := Low.labels φ (fun w : GoodWord C (n+1) => portPair w.val) x
    matching Prod.swap w = proportion Prod.swap w :=
  probability Prod.swap_swap _ _ (single_diag φ x)

theorem double_probability (φ : E × Bool ≃ V × Fin (n+1)) (x : V → TwoWords C n) :
    let w := Low.labels φ wordPorts x
    matching Prod.swap w = proportion Prod.swap w :=
  probability Prod.swap_swap _ _ (double_diag φ x)

end Response.Regular.Pivot
