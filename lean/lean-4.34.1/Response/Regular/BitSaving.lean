module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Response.Regular.OrdinaryMiddle
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

theorem bit_saving {m n k b c : ℕ} {z : ℝ} (hz : 0 ≤ z) (hk : 0 < k)
    (h : m * (2^b)^2 ≤ n * (2^c)^2)
    (gap : (c:ℝ) + 0.475*z/k ≤ b) :
    (m:ℝ) ≤ exp (-(z*(0.64/k))) * n := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  have e : (m:ℝ) * ((2:ℝ)^b)^2 ≤ n * ((2:ℝ)^c)^2 := by exact_mod_cast h
  have l : (0.69:ℝ) ≤ log 2 := by linarith only [Real.log_two_gt_d9]
  have h2 (i : ℕ) : exp (2*((i:ℝ)*log 2)) = ((2:ℝ)^i)^2 := by
    have e2 := exp_natCast_mul 2 ((i:ℝ)*log 2)
    rw [Nat.cast_ofNat,exp_natCast_mul,exp_log (by norm_num : (0:ℝ)<2)] at e2
    exact e2
  have r : (m:ℝ) ≤ exp (2*((c:ℝ)-b)*log 2) * n := by
    rw [show 2*((c:ℝ)-b)*log 2 = 2*((c:ℝ)*log 2)-2*((b:ℝ)*log 2) by ring,
      exp_sub,h2,h2]
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm _ (n:ℝ)]
    exact e
  refine r.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (Nat.cast_nonneg _))
  rw [← mul_div_assoc,← neg_div,le_div_iff₀ hp]
  rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ hp] at gap
  linarith only [mul_le_mul_of_nonneg_right gap (log_nonneg (by norm_num : (1:ℝ) ≤ 2)),
    mul_le_mul_of_nonneg_left l (show 0 ≤ z by positivity), show 0 ≤ z by positivity]

end Response.Regular
