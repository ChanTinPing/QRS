module

public import Response.Zigzag.Tilt
@[expose] public section
open Real
noncomputable section
namespace Response.Zigzag.Tilt
structure Bracket (n b : ℕ) (K : ℝ) : Prop where
  size : 50 ≤ b
  pos : 0 < K
  low : (b-5:ℝ) * K ≤ n
  high : (n:ℝ) ≤ (b-2:ℝ) * K

def fits (n b q : ℕ) := 20 * q * b ≤ n

def X (n b q : ℕ) : ℝ := n - q*(b:ℝ)
def J (K : ℝ) (q : ℕ) := K - q

variable {n b q : ℕ} {K : ℝ}
theorem budget (hf : fits n b q) : 20 * q * b ≤ 2*n := by unfold fits at hf; omega

theorem Bracket.room (h : Bracket n b K) (hf : 20 * q * b ≤ 2*n) :
    0 < J K q ∧ (n:ℝ)/(4*b) ≤ J K q ∧ 1 < X n b q / J K q ∧
    X n b q / J K q < b-1 ∧ (b:ℝ) - X n b q / J K q ≤ 12 := by
  have hb : 50 ≤ (b:ℝ) := by exact_mod_cast h.size
  have hn : 20 * (q:ℝ) * b ≤ 2*n := by exact_mod_cast hf
  have hp := h.pos
  have hu := h.high
  have hl := h.low
  have hx : 2 * q ≤ K := by
    apply le_of_mul_le_mul_right _ (show 0 < (b:ℝ) by linarith)
    linarith [show 0 ≤ (q:ℝ)*b by positivity]
  have hj : 0 < K-q := by linarith
  unfold X J
  refine ⟨hj,?_,(lt_div_iff₀ hj).mpr ?_,(div_lt_iff₀ hj).mpr ?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith [show 0 ≤ (q:ℝ)*b by positivity]
  · nlinarith [mul_le_mul_of_nonneg_right hb hj.le]
  · linarith [Nat.cast_nonneg (α := ℝ) q]
  rw [sub_le_comm,le_div_iff₀ hj]
  linarith
end Response.Zigzag.Tilt
