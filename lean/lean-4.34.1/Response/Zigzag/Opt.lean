module

public import Response.Zigzag.Solve
public import Response.Zigzag.Bracket
public import Response.Zigzag.Dir
@[expose] public section
open Real Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Tilt
variable {n b q : ℕ} {K : ℝ}
def yStar (b : ℕ) (x j : ℝ) :=
  if h : ∃ y, critical b x j y then h.choose else 0

theorem stationary (h : Bracket n b K) (hf : 20 * q * b ≤ 2*n) :
    critical b (X n b q) (J K q) (yStar b (X n b q) (J K q)) := by
  obtain ⟨_,_,h₁,h₂,_⟩ := h.room hf
  have he : ∃ y, critical b (X n b q) (J K q) y :=
    solve h₁ h₂ (le_trans (by decide : 2 ≤ 50) h.size)
  unfold yStar
  rw [dite_eq_left he]
  exact he.choose_spec

def termWeight (n b : ℕ) (K : ℝ) (q : ℕ) :=
  exp (logWeight b (X n b q) (J K q) (yStar b (X n b q) (J K q)))

theorem fits_before (hf : fits n b (q+1)) : fits n b q :=
  (Nat.mul_le_mul_right b (Nat.mul_le_mul_left 20 (Nat.le_succ q))).trans hf

theorem term_ratio (h : Bracket n b K) (hf : fits n b (q+1)) :
    price n b * termWeight n b K q ≤ termWeight n b K (q+1) := by
  have hj : J K (q+1) = J K q - 1 := by unfold J; push_cast; ring
  have hx : X n b (q+1) = X n b q - b := by unfold X; push_cast; ring
  obtain ⟨hp,hl,h1,_,hg⟩ := h.room (budget hf)
  have hu := (lt_div_iff₀ hp).mp h1
  rw [hj] at hp hl
  rw [hx,hj] at hu
  have he := gap_eq (show 2 ≤ b by have := h.size; omega) (stationary h (budget hf))
  have hz := he.le.trans hg
  unfold termWeight
  generalize yStar b (X n b (q+1)) (J K (q+1)) = z at hz ⊢
  rw [hx,hj]
  exact step_estimate h.size (by linarith)
    (show X n b q ≤ n by unfold X; exact sub_le_self _ (by positivity))
    (by linarith) hl (stationary h (budget (fits_before hf))) hz
end Response.Zigzag.Tilt
