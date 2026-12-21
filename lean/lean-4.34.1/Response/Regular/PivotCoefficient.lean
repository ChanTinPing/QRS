module

public import Response.Regular.PivotProbability
@[expose] public section

open Finset Equiv Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.Pivot

variable {A X V E : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V] {n : ℕ}

def collapsed (τ : A → A) (t : A → ℕ) (u : Set.range (cls τ)) :=
  (∑ a, if label τ a = u then t a else 0) / 2

omit [DecidableEq E] in
theorem collapse (τ : A → A) (w : E × Bool → A) :
    collapsed τ (histogram w) = classCounts τ w := by
  funext u
  unfold collapsed classCounts
  have e (a) : (if label τ a = u then histogram w a else 0) =
      ∑ i, if w i = a then (if label τ a = u then 1 else 0) else (0:ℕ) := by
    by_cases h : label τ a = u <;> simp [h,hist_sum]
  simp only [e]
  rw [sum_comm]
  simp [hist_sum]

def ratioAt (τ : A → A) (m : ℕ) (t : A → ℕ) :=
  if ∀ a, t a = t (τ a) then
    (m.factorial:ℝ) * (∏ a, ((t a).factorial:ℝ)) *
      (∏ b, (histogram (label τ) b:ℝ) ^ collapsed τ t b) /
    (((m*2).factorial:ℝ) * ∏ b, ((collapsed τ t b).factorial:ℝ))
  else 0

def coefficient (m N : ℕ) (τ : A → A) (f : X → Fin (n+1) → A) (t : X → ℕ) :=
  ((N.factorial:ℝ) / ∏ x, ((t x).factorial:ℝ)) * ratioAt τ m (joinedCounts f t)

omit [DecidableEq E] in
theorem rate_formula (τ : A → A) (f : X → Fin (n+1) → A)
    (φ : E × Bool ≃ V × Fin (n+1)) (v : V → X) :
    ways V (histogram v) * proportion τ (Low.labels φ f v) =
      coefficient (Fintype.card E) (Fintype.card V) τ f (histogram v) := by
  have t : histogram (Low.labels φ f v) = joinedCounts f (histogram v) :=
    hist_join f v φ
  rw [coefficient,← t,← ways_exact v,mul_div_cancel_right₀ _ (prod_pos
    (fun _ _ => by positivity)).ne',ratioAt,collapse,proportion,Fintype.card_prod,Fintype.card_bool]

end Response.Regular.Pivot
