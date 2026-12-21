module

public import Response.Zigzag.LogSlope
@[expose] public section
open Real
noncomputable section
namespace Response.Zigzag.Tilt
def slope (n b : ℕ) := (b:ℝ)*(4+2*(b:ℝ))+48 + log n
variable {n b q : ℕ} {K L : ℝ}
theorem slope_nn (n b : ℕ) : 0 ≤ slope n b := by
  have h : 0 ≤ log n := by
    by_cases hn : n = 0
    · simp [hn]
    exact log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn)
  unfold slope
  positivity

theorem slope_bound (h : Bracket n b K) (hn : 4*b ≤ n) (hf : 20 * q * b ≤ 2*n) :
    |log (Z b (yStar b (X n b q) (J K q))) - log (J K q)| ≤ slope n b := by
  have hb := h.size
  obtain ⟨hp,hl,_,_,hg⟩ := h.room hf
  have hv : 1 ≤ J K q := by
    apply le_trans _ hl
    rw [one_le_div (by have : 0 < b := by omega
                       positivity)]
    exact_mod_cast hn
  have hu : J K q ≤ n := by
    have h50 : (50:ℝ) ≤ b := by exact_mod_cast hb
    have hi := mul_le_mul_of_nonneg_right h50 h.pos.le
    unfold J
    linarith [h.low,h.pos,Nat.cast_nonneg (α := ℝ) q]
  have he := gap_eq (by omega : 2 ≤ b) (stationary h hf)
  have hx : 2 ≤ b - X n b q / J K q := by
    rw [le_sub_comm,div_le_iff₀ hp]
    unfold X J
    linarith [h.high,Nat.cast_nonneg (α := ℝ) q]
  have ha := log_nonneg hv
  have hc := log_le_log hp hu
  have hd := lower_y hb (he.le.trans hg)
  have hh := upper_y hb (hx.trans he.ge) (he.le.trans hg)
  unfold slope
  rw [abs_le]
  constructor <;> linarith [show 0 ≤ (b:ℝ)*(4+2*(b:ℝ)) by positivity]

theorem compare (h : Bracket n b K) (hl : Bracket n b L) (hn : 4*b ≤ n)
    (hf : 20 * q * b ≤ 2*n) :
    termWeight n b K q ≤ exp (|K-L| * slope n b) * termWeight n b L q := by
  let z := yStar b (X n b q) (J L q)
  have hj := (h.room hf).1
  have ht := tangent hj (hl.room hf).1
  have hh := tilt_min (by have := h.size; omega : 2 ≤ b) hj (stationary h hf) z
  have ha : (K-L) * (log (Z b z) - log (J L q)) ≤ |K-L| * slope n b :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (slope_bound hl hn hf) (abs_nonneg _))
  rw [termWeight,termWeight,← exp_add,exp_le_exp]
  unfold logWeight free at *
  have he : K-L = J K q - J L q := by unfold J; ring
  rw [he] at ha
  dsimp [z] at *
  rw [he]
  linarith
end Response.Zigzag.Tilt
