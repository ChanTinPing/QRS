module

public import Response.Zigzag.Phase
public import Mathlib.Data.Nat.Choose.Cast
@[expose] public section
open Real Filter
noncomputable section
namespace Response.Zigzag

theorem logstep {x : ℝ} (hx : 0 < x) :
    x * (log (x+1) - log x) ≤ 1 ∧ 1 ≤ (x+1)*(log (x+1) - log x) := by
  have h : 0 < x+1 := by linarith
  have ha := log_le_sub_one_of_pos (div_pos h hx)
  have hb := log_le_sub_one_of_pos (div_pos hx h)
  rw [log_div h.ne' hx.ne'] at ha
  rw [log_div hx.ne' h.ne'] at hb
  constructor
  · have h' := (le_div_iff₀ hx).mp (show log (x+1)-log x + 1 ≤ (x+1)/x by linarith)
    linarith
  have h' := (le_div_iff₀ h).mp (show log x-log (x+1) + 1 ≤ x/(x+1) by linarith)
  linarith

theorem factorial_error {j : ℕ} (hj : 1 ≤ j) :
    1 ≤ log (j.factorial:ℝ) - j * log j + j ∧
    log (j.factorial:ℝ) - j * log j + j ≤ 1 + log j := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h := logstep (by exact_mod_cast hn : (0:ℝ) < n)
    rw [Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity)
      (by exact_mod_cast Nat.factorial_ne_zero n)]
    push_cast
    constructor <;> linarith

theorem choose_error {n j : ℕ} (hj : 1 ≤ j) (hn : j < n) :
    j * log ((n:ℝ) - j) - j * log j + j - (1 + log j) ≤ log (n.choose j : ℝ) ∧
    log (n.choose j : ℝ) ≤ j * log n - j * log j + j := by
  have h1 : 0 < j.factorial := Nat.factorial_pos j
  have h2 : 0 < n.choose j := Nat.choose_pos hn.le
  have h3 := factorial_error hj
  have h4 : 0 < (n:ℝ) - j := sub_pos.mpr (by exact_mod_cast hn)
  have hl : ((n:ℝ)-j)^j ≤ (j.factorial:ℝ) * (n.choose j : ℝ) := by
    rw [← Nat.cast_sub hn.le]
    exact_mod_cast (Nat.pow_le_pow_left (by omega : n-j ≤ n+1-j) j).trans
      ((n.pow_sub_le_descFactorial j).trans_eq (Nat.descFactorial_eq_factorial_mul_choose n j))
  have hu : (j.factorial:ℝ) * (n.choose j : ℝ) ≤ (n:ℝ)^j := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n j).symm.le.trans
      (n.descFactorial_le_pow j)
  have ha := log_le_log (by positivity) hl
  have hb := log_le_log (by positivity) hu
  rw [log_mul (by positivity) (by positivity),log_pow] at ha hb
  constructor <;> linarith
end Response.Zigzag
