module

public import Response.SATModel.Midpoint
@[expose] public section

/-!
# Stable dyadic subdivision of a signed sequence

A naive bound iterates the absolute row sum > 1. Instead track the
maximum level and the maximum adjacent difference together. Their sum
increases by at most twice the new midpoint error, independently of
the number of layers.
-/
noncomputable section
namespace Response.SATModel.Refine

structure Stable (u : ℕ → ℝ) (L U : ℕ) (E D : ℝ) : Prop where
  nn : 0 ≤ D
  level : ∀ i, L ≤ i → i ≤ U → |u i| ≤ E
  jump : ∀ i, L ≤ i → i < U → |u (i+1)-u i| ≤ D

variable {u v : ℕ → ℝ} {L U : ℕ} {E D δ : ℝ}

theorem Stable.stencil_error (hu : Stable u L U E D) {n : ℕ}
    (hl : L ≤ n) (hr : n+7 ≤ U) :
    |stencil u n - (u (n+3)+u (n+4))/2| ≤ D/4 := by
  have h (k : ℕ) (hk : k ≤ 6) :=
    abs_le.mp (hu.jump (n+k) (by omega) (by omega))
  have h₀ := h 0 (by omega)
  have h₁ := h 1 (by omega)
  have h₂ := h 2 (by omega)
  have h₄ := h 4 (by omega)
  have h₅ := h 5 (by omega)
  have h₆ := h 6 (by omega)
  norm_num [Nat.add_assoc] at h₀ h₁ h₂ h₄ h₅ h₆
  unfold stencil node
  rw [abs_le]
  constructor <;> linarith only [hu.nn,h₀,h₁,h₂,h₄,h₅,h₆]

theorem Stable.midpoint (hu : Stable u L U E D)
    (hodd : ∀ n, L ≤ n → n+7 ≤ U → |v (2*n+7)-stencil u n| ≤ δ)
    (i : ℕ) (hi : L+3 ≤ i) (hi' : i+4 ≤ U) :
    |v (2*i+1) - (u i + u (i+1))/2| ≤ D/4+δ := by
  have h := hu.stencil_error (n:=i-3) (by omega) (by omega)
  have h₁ := hodd (i-3) (by omega) (by omega)
  rw [show i-3+3=i by omega,show i-3+4=i+1 by omega] at h
  rw [show 2*(i-3)+7=2*i+1 by omega] at h₁
  rw [add_comm (D/4) δ]
  exact (abs_sub_le _ (stencil u (i-3)) _).trans (add_le_add h₁ h)

theorem Stable.advance (hu : Stable u L U E D) (he : 0 ≤ δ)
    (heven : ∀ i, v (2*i) = u i)
    (hodd : ∀ n, L ≤ n → n+7 ≤ U → |v (2*n+7)-stencil u n| ≤ δ)
    {l r : ℕ} (hl : 2*L+8 ≤ l) (hr : r+8 ≤ 2*U) :
    Stable v l r (E+D/4+δ) (3*D/4+δ) := by
  refine ⟨by linarith only [hu.nn,he],?_,?_⟩
  · intro k h₁ h₂
    rcases Nat.even_or_odd' k with ⟨i,h|h⟩
    · rw [h,heven]
      exact (hu.level _ (by omega) (by omega)).trans (by linarith only [hu.nn,he])
    rw [h,abs_le]
    have h₃ := abs_le.mp (hu.midpoint hodd i (by omega) (by omega))
    have h₄ := abs_le.mp (hu.level i (by omega) (by omega))
    have h₅ := abs_le.mp (hu.level (i+1) (by omega) (by omega))
    constructor <;> linarith only [h₃,h₄,h₅]
  · intro k h₁ h₂
    rcases Nat.even_or_odd' k with ⟨i,h|h⟩
    · rw [h,heven,abs_le]
      have h₃ := abs_le.mp (hu.midpoint hodd i (by omega) (by omega))
      have h₄ := abs_le.mp (hu.jump i (by omega) (by omega))
      constructor <;> linarith only [h₃,h₄]
    rw [h,show 2*i+1+1=2*(i+1) by omega,heven,abs_le]
    have h₃ := abs_le.mp (hu.midpoint hodd i (by omega) (by omega))
    have h₄ := abs_le.mp (hu.jump i (by omega) (by omega))
    constructor <;> linarith only [h₃,h₄]

#print axioms Stable.advance
end Response.SATModel.Refine
