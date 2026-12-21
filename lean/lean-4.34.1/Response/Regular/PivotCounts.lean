module

public import Response.Regular.PivotAction
@[expose] public section

open Finset Filter Topology Real Response.ER.Profile
noncomputable section
namespace Response.Regular.Pivot

variable {A : Type} [Fintype A] [DecidableEq A] {τ : A → A}

theorem orbit_laws (inv : Function.Involutive τ) (c : A → ℕ) {m : ℕ}
    (size : ∑ a, c a = m*2)
    (sym : ∀ a, c a = c (τ a)) (z : A) (only : ∀ a, τ a = a → a ≠ z → c a = 0) :
    let p := label τ
    let u := collapsed τ c
    (∀ a, histogram p (p a) * c a = 2*u (p a)) ∧
    ratioAt τ m c = scale m u / scale (m*2) c * exp (-action (m*2) c/2) := by
  obtain ⟨w,rfl⟩ := realize (I:=Fin m × Bool) c (by simpa using size)
  obtain ⟨v,h⟩ := realize_pairs inv w sym (even_fixed inv w sym z only)
  refine ⟨?_,by simpa only [Fintype.card_fin] using ratio_at inv w sym z only⟩
  intro a
  rw [collapse,counts_formula inv w v h,h,orbit_hist inv (label_iff inv),label_size inv]
  split <;> ring

variable {X : Type} [Fintype X] {n : ℕ}

theorem joined_size (f : X → Fin (n+1) → A) (t : X → ℕ) :
    (∑ a, joinedCounts f t a) = (∑ x, t x)*(n+1) := by
  unfold joinedCounts letterCounts
  rw [sum_comm]
  simp only [← mul_sum,total,Fintype.card_fin,← sum_mul]

theorem extract (inv : Function.Involutive τ)
    (f : X → Fin (n+1) → A) (t : X → ℕ) {N m : ℕ} (size : ∑ x, t x = N)
    (slots : N*(n+1) = m*2)
    (z : A) (only : ∀ a, τ a = a → a ≠ z → joinedCounts f t a = 0)
    (sym : ∀ a, joinedCounts f t a = joinedCounts f t (τ a)) :
    let c := joinedCounts f t
    let u := collapsed τ c
    coefficient m N τ f t / exp (action N t - action (m*2) c/2) =
      scale N t * (scale m u / scale (m*2) c) := by
  intro c u
  have g : ∑ a, c a = m*2 := by rw [joined_size,size,slots]
  have w := (orbit_laws inv c g sym z only).2
  rw [coefficient,stirling _ _ size]
  change _ * ratioAt τ m c / _ = _
  rw [w,sub_eq_add_neg,← neg_div,exp_add]
  unfold u
  field_simp

end Response.Regular.Pivot
