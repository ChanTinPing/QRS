module

public import Response.Zigzag.Price
public import Response.Zigzag.Free
@[expose] public section
open Real
noncomputable section
namespace Response.Zigzag.Tilt
variable {n b : ℕ} {x j y z : ℝ}

theorem step_estimate (hb : 50 ≤ b) (hx : (b:ℝ) < x) (hx' : x ≤ n)
    (hj : 1 < j) (hj' : (n:ℝ)/(4*b) ≤ j-1)
    (hc : critical b x j y) (hz : gap b z ≤ 12) :
    price n b * exp (logWeight b x j y) ≤ exp (logWeight b (x-b) (j-1) z) := by
  have hx0 : 0 < x := by linarith [(Nat.cast_nonneg (α := ℝ) b)]
  have hn : 0 < (n:ℝ) := hx0.trans_le hx'
  have h2 : 2 ≤ b := by omega
  have h1 := exp_le_exp.mpr (step_log h2 hx hj hc z)
  rw [exp_sub,exp_sub,exp_add,exp_log (by linarith : 0 < j-1),
    exp_log (z_pos h2 z),exp_natCast_mul _ (log x),exp_log hx0,exp_sub] at h1
  rw [← le_div_iff₀ (exp_pos _)]
  apply le_trans _ h1
  have ht : (j-1)*p b z b*(d b/x^b) = (j-1)*exp (b*z)/Z b z/x^b := by
    have := d_pos b
    unfold p monomial
    field_simp
  rw [← ht]
  exact mul_le_mul (mul_le_mul hj' (lower hb hz) floor_pos.le (by linarith))
    (div_le_div_of_nonneg_left (d_pos b).le (pow_pos hx0 _)
      (pow_le_pow_left₀ hx0.le hx' b)) (by have := d_pos b; positivity)
    (mul_nonneg (by linarith) (p_pos h2 z b).le)
end Response.Zigzag.Tilt
