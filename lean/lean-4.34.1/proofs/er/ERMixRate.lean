module

public import ERMixLowExp
public import ERMixCov
public import ERMixEdgePower
@[expose] public section

/-! Uniform error estimates on the degree window. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical
open Response.ER.Reverse (avg_sub avg_right)
open Real
variable {k : ℕ} {d : ℝ} (G : Chart.Grid k) (w : Scale k d)

include w

theorem tiny_rate : 1000 * (log k / k) ≤ 1 := by
  rw [←mul_div_assoc,div_le_iff₀ w.kp]
  nlinarith [w.strong,w.hL]

theorem exp_small {x : ℝ} (hx : x ≤ 100 * (log k / k)) : exp x ≤ 2 := by
  have h : x ≤ 1/2 := by linarith [tiny_rate w]
  have c := mul_le_mul_of_nonneg_right h (exp_pos x).le
  linarith [Low.exp_lin (x := x)]

theorem r_floor (hw : avg G.u G.bare ≤ 1/((k:ℝ)-1)) :
    1 - 2/(k:ℝ) ≤ r G := by
  rw [r_eq G w.hk]
  apply sub_le_sub le_rfl
  exact hw.trans ((div_le_div_iff₀ (by linarith [w.huge]) w.kp).mpr (by linarith [w.huge]))

theorem r_rate (hw : avg G.u G.bare ≤ 1/((k:ℝ)-1)) :
    2 * log k - 6 * (log k / k) ≤ d / k * r G := by
  have hd : 2 * log k - 2 * (log k / k) ≤ d / (k:ℝ) := by
    rw [le_div_iff₀ w.kp,sub_mul,mul_assoc (2:ℝ) (_/_),div_mul_cancel₀ _ w.kp.ne']
    linarith only [w.lo]
  have e := mul_le_mul_of_nonneg_left (r_floor G w hw) (div_nonneg w.pos.le w.kp.le)
  have f := mul_le_mul_of_nonneg_right (Low.rate w) (show 0 ≤ 2/(k:ℝ) by positivity)
  simp only [div_eq_mul_inv] at e f hd ⊢
  linarith

theorem star_decay (hw : avg G.u G.bare ≤ 1/((k:ℝ)-1)) {x : ℝ}
    (hx : x ≤ 1 - avg G.joint (p G)) : exp (d*(x-1)) ≤ 2/(k:ℝ)^2 := by
  rw [le_div_iff₀ (sq_pos_of_pos w.kp)]
  conv_lhs => rhs; rw [← w.exp_log,← Real.exp_natCast_mul]
  rw [← Real.exp_add]
  apply exp_small w
  have e := r_rate G w hw
  rw [r,←mul_assoc,div_mul_cancel₀ _ w.kp.ne'] at e
  push_cast
  linarith only [e,mul_le_mul_of_nonneg_left hx w.pos.le,div_nonneg w.Lpos.le w.kp.le]

theorem p_le_half (z : G.D × G.X) : p G z ≤ 1/2 := Low.small_p G w z

theorem p_survive (z : G.D × G.X) : 0 < 1 - p G z := by linarith [p_le_half G w z]

theorem p_ratio (z : G.D × G.X) : 1/(1-p G z) ≤ 1 + 2/(k:ℝ) := by
  refine le_trans ?_ (add_le_add (le_refl 1) (show 2*p G z ≤ 2/(k:ℝ) by
    simpa only [← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left
      (p_unit G z).2 (by norm_num : (0:ℝ) ≤ 2)))
  rw [div_le_iff₀ (p_survive G w z)]
  nlinarith [(p_unit G z).1,p_le_half G w z]

#print axioms star_decay
end Response.ERLower.Mixed
