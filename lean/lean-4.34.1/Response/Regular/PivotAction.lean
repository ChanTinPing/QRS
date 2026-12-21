module

public import Response.Regular.PivotRatioIdentity
@[expose] public section

open Finset Filter Topology Real Response.ER.Profile
noncomputable section
namespace Response.Regular.Pivot

variable {A E : Type} [Fintype A] [DecidableEq A] [Fintype E] {τ : A → A}

theorem ratio_at (inv : Function.Involutive τ) (w : E × Bool → A)
    (sym : ∀ a, histogram w a = histogram w (τ a))
    (z : A) (only : ∀ a, τ a = a → a ≠ z → histogram w a = 0) :
    ratioAt τ (Fintype.card E) (histogram w) =
      scale (Fintype.card E) (collapsed τ (histogram w)) /
      scale (Fintype.card E*2) (histogram w) * exp (-action (Fintype.card E*2) (histogram w)/2) := by
  obtain ⟨v,h⟩ := realize_pairs inv w sym (even_fixed inv w sym z only)
  rw [ratioAt,ite_eq_left sym,collapse,counts_formula inv w v h]
  refine ratio_identity _ (label_onto τ) _ _ (total _) ?_ ?_
  · rw [total,Fintype.card_prod,Fintype.card_bool]
  · intro a
    rw [h,orbit_hist inv (label_iff inv),label_size inv]
    split <;> ring

variable {X V : Type} [Fintype X] [DecidableEq X] [Fintype V] {n : ℕ}

theorem coefficient_at (inv : Function.Involutive τ)
    (f : X → Fin (n+1) → A) (φ : E × Bool ≃ V × Fin (n+1)) (v : V → X)
    (z : A) (only : ∀ a, τ a = a → a ≠ z → histogram (Low.labels φ f v) a = 0)
    (sym : ∀ a, joinedCounts f (histogram v) a = joinedCounts f (histogram v) (τ a)) :
    let m := Fintype.card E
    let N := Fintype.card V
    let c := joinedCounts f (histogram v)
    coefficient m N τ f (histogram v) =
      scale N (histogram v) * (scale m (collapsed τ c) / scale (m*2) c) *
      exp (action N (histogram v) - action (m*2) c / 2) := by
  intro m N c
  have t : histogram (Low.labels φ f v) = c := hist_join f v φ
  have h := ratio_at inv (Low.labels φ f v) (by rw [t]; exact sym) z only
  rw [t] at h
  rw [coefficient,stirling _ _ (total v)]
  change _ * ratioAt τ (Fintype.card E) c = _
  rw [h]
  rw [sub_eq_add_neg,← neg_div,exp_add]
  unfold m N
  ring

end Response.Regular.Pivot
