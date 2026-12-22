module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
@[expose] public section

namespace Response.SATSign

/-- A maximum calculation without differentiation: t ≤ exp(t-1). -/
theorem damped_power_le {u d : ℝ} (hu : 0 ≤ u) (hd : 0 < d) {k : ℕ} (hk : 0 < k) :
    u^k*Real.exp (-d*u) ≤ (((k:ℝ)/d)*Real.exp (-1))^k := by
  have hk' : (0:ℝ) < (k:ℝ) := by exact_mod_cast hk
  let t := d*u/(k:ℝ)
  have hT : t ≤ Real.exp (t-1) := by linarith [Real.add_one_le_exp (t-1)]
  have he := mul_le_mul_of_nonneg_left hT (div_nonneg hk'.le hd.le)
  have hx : (k:ℝ)/d*t=u := by unfold t; field_simp [hd.ne',hk'.ne']
  rw [hx] at he
  have hpow := pow_le_pow_left₀ hu he k
  calc
    _ ≤ (((k:ℝ)/d)*Real.exp (t-1))^k * Real.exp (-d*u) :=
      mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = _ := by
      rw [mul_pow, mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
      congr 2
      unfold t
      field_simp [hk'.ne']
      ring

/-- Pointwise majorant for differentiating a Mellin moment at a positive
order. It remains valid at input zero, which has zero positive powers. -/
theorem mellin_point_bound {p s b : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hb : 0 ≤ b) (hs : b<s) {k : ℕ} (hk : 0<k) :
    p^s * |Real.log p|^k ≤ p^b * (((k:ℝ)/(s-b))*Real.exp (-1))^k := by
  rcases hp.eq_or_lt with h|h
  · rw [← h,Real.zero_rpow (show s≠0 by linarith),zero_mul]
    positivity
  · have hu : 0 ≤ -Real.log p := neg_nonneg.mpr (Real.log_nonpos h.le hp')
    have hd : 0 < s-b := sub_pos.mpr hs
    have hPow := damped_power_le hu hd hk
    rw [abs_of_nonpos (Real.log_nonpos h.le hp')]
    have hEq : p^s * (-Real.log p)^k =
        p^b*((-Real.log p)^k*Real.exp (-(s-b)*(-Real.log p))) := by
      rw [Real.rpow_def_of_pos h, Real.rpow_def_of_pos h]
      rw [show Real.log p*s = Real.log p*b + -(s-b)*(-Real.log p) by ring, Real.exp_add]
      ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_left hPow (Real.rpow_nonneg hp _)

theorem e_rational_lower : (27182818284590:ℝ)/10^13 < Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (show (0:ℝ)≤1 by norm_num) 20
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

end Response.SATSign
