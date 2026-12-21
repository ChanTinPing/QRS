module

public import Response.Regular.PivotCoefficient
@[expose] public section

open Finset Equiv Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.Pivot

variable {A X V E : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V] {n : ℕ}

theorem exact_types (τ : A → A) (f : X → Fin (n+1) → A)
    (φ : E × Bool ≃ V × Fin (n+1))
    (ok : ∀ v, matching τ (Low.labels φ f v) = proportion τ (Low.labels φ f v))
    (s : Finset (X → ℕ)) (size : ∀ t ∈ s, ∑ x, t x = Fintype.card V) :
    (∑ v : V → X, if histogram v ∈ s then matching τ (Low.labels φ f v) else 0) =
      ∑ t ∈ s, coefficient (Fintype.card E) (Fintype.card V) τ f t := by
  let F := fun v => matching τ (Low.labels φ f v)
  have cut (v : V → X) : (if histogram v ∈ s then F v else 0) =
      ∑ t ∈ s, if histogram v = t then F v else 0 := by simp
  change (∑ v : V → X, if histogram v ∈ s then F v else 0) = _
  simp only [cut]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨v,rfl⟩ := realize t (size t ht)
  rw [← rate_formula τ f φ v,ways,sum_mul]
  refine sum_congr rfl fun u _ => ?_
  split
  next h =>
    rw [one_mul]
    unfold F
    rw [ok]
    have same : histogram (Low.labels φ f u) = histogram (Low.labels φ f v) := by
      unfold Low.labels
      rw [hist_join,hist_join,h]
    unfold proportion
    rw [← collapse,← collapse,same]
  next => rw [zero_mul]

variable {C : Type} [Fintype C] [DecidableEq C]

theorem single_types (φ : E × Bool ≃ V × Fin (n+1))
    (s : Finset (GoodWord C (n+1) → ℕ)) (size : ∀ t ∈ s, ∑ x, t x = Fintype.card V) :
    let f := fun w : GoodWord C (n+1) => portPair w.val
    (∑ v : V → GoodWord C (n+1), if histogram v ∈ s then
      matching Prod.swap (Low.labels φ f v) else 0) =
      ∑ t ∈ s, coefficient (Fintype.card E) (Fintype.card V) Prod.swap f t :=
  exact_types _ _ φ (single_probability φ) s size

theorem double_types (φ : E × Bool ≃ V × Fin (n+1))
    (s : Finset (TwoWords C n → ℕ)) (size : ∀ t ∈ s, ∑ x, t x = Fintype.card V) :
    (∑ v : V → TwoWords C n, if histogram v ∈ s then
      matching Prod.swap (Low.labels φ wordPorts v) else 0) =
      ∑ t ∈ s, coefficient (Fintype.card E) (Fintype.card V) Prod.swap wordPorts t :=
  exact_types _ _ φ (double_probability φ) s size

end Response.Regular.Pivot
