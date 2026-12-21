module

public import Response.Regular.PriceLimit
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

def tailConstant := 256 * exp 2 * 153600000 * (2*exp 1)

theorem regular_tail_small {k d v W : ℝ} {s : ℕ} (hk : 1 ≤ k)
    (hl : tailConstant ≤ k) (hd : 0 ≤ d) (large : d ≤ k^2)
    (hs : s ≤ 4) (hv : v ≤ 1) :
    256*k^s*(exp 2*(d^2*(153600000*k^3*W^2))*(2*exp v)/(√k)^64) ≤ (1/k)^2*W^2 := by
  have kp : 0 < k := by linarith
  have e : (√k)^64 = k^32 := by
    rw [show 64 = 2*32 from rfl,pow_mul,sq_sqrt kp.le]
  have a : k^s*d^2 ≤ k^4*(k^2)^2 :=
    mul_le_mul (pow_le_pow_right₀ hk hs) (pow_le_pow_left₀ hd large _) (by positivity)
      (by positivity)
  rw [e,← mul_div_assoc,div_le_iff₀ (by positivity)]
  calc
    _ = (k^s*d^2)*(256*exp 2*153600000*(2*exp v))*(k^3*W^2) := by ring
    _ ≤ k^4*(k^2)^2 * k * (k^3*W^2) := by
      have b := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hv)
        (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ 256*exp 2*153600000)).trans hl
      exact mul_le_mul_of_nonneg_right (mul_le_mul a b (by positivity) (by positivity))
        (by positivity)
    _ = k^12 * W^2 := by ring
    _ ≤ k^30 * W^2 := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hk (by decide)) (sq_nonneg _)
    _ = _ := by field_simp

end Response.Regular
