module

public import ERMixCrossBound
@[expose] public section

/-! Split only at the scale where the exponential factor is bounded
by an absolute constant. Above it the squared deficit pays the cost. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical

variable {k : ℕ} {d : ℝ} (G : Chart.Grid k)
open Real
namespace Cross
variable (h : Scale k d)

include h

theorem K_one (a : Fin k) : 1 ≤ K G a :=
  one_le_exp_iff.mpr (mul_nonneg (mul_nonneg (by norm_num) h.Lpos.le) (sqrt_nonneg _))

theorem K_budget (a : Fin k) (ha : 1-0.000001 ≤ t G a a) :
    K G a ^ 2 ≤ 10000 + exp (0.2*log k) * loss G a ^ 2 := by
  let e := loss G a
  have en : 0 ≤ e := loss_nn G a
  have eu : e ≤ 0.000001 := by unfold e loss; linarith [(r_unit G h.hk).2]
  have e1 : √e ≤ 0.001 := sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have hl := h.Lpos
  rw [K,← Real.exp_natCast_mul]
  push_cast
  change exp (2 * (4 * log k * √e)) ≤ 10000 + exp _ * e ^ 2
  by_cases u : log k * √e ≤ 1
  · have hex : exp 8 ≤ 10000 := by
      have x := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le 8
      rw [← Real.exp_natCast_mul] at x
      norm_num at x
      linarith
    exact (exp_le_exp.mpr (by linarith : 2 * (4 * log k * √e) ≤ 8)).trans
      (hex.trans (le_add_of_nonneg_right (by positivity)))
  have x : 1 ≤ (log k)^4*e^2 := by
    have p := one_le_pow₀ (le_of_not_ge u) (n:=4)
    rw [mul_pow,show (√e)^4 = e^2 by rw [show 4 = 2*2 by norm_num,pow_mul,Real.sq_sqrt en]] at p
    exact p
  have aux : (log k)^4 ≤ exp (0.1*log k) := by
    have b : (log k)^2 ≤ exp (0.05*log k) := by nlinarith [h.exp,sq_nonneg (log k)]
    have q := mul_self_le_mul_self (sq_nonneg _) b
    rw [← Real.exp_add] at q
    convert q using 1
    · ring
    congr 1; ring
  refine le_trans ?_ (le_add_of_nonneg_left (by norm_num))
  calc
    _ ≤ exp (2*(4*log k*√e)) * ((log k)^4 * e^2) := le_mul_of_one_le_right (exp_pos _).le x
    _ ≤ exp (2*(4*log k*√e)) * (exp (0.1*log k) * e^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right aux (sq_nonneg _)) (exp_pos _).le
    _ ≤ _ := by
      rw [← mul_assoc,← Real.exp_add]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
        (by linarith [mul_le_mul_of_nonneg_left e1 hl.le])) (sq_nonneg _)

theorem budget_factor (B : Finset (Fin k)) :
    6 * (1/(k:ℝ) + radius B) * exp (0.2*log k) ≤ 1 := by
  have kp := h.kp
  have e : exp (0.5*log k)^2 = k := by
    rw [pow_two,← Real.exp_add,show 0.5*log k + 0.5*log k = log k by ring,h.exp_log]
  have u : 1/(k:ℝ) ≤ 1/exp (0.5*log k) :=
    one_div_le_one_div_of_le (exp_pos _) ((exp_le_exp.mpr (by linarith [h.Lpos] :
      0.5*log k ≤ log k)).trans_eq h.exp_log)
  have v : radius B ≤ 1/exp (0.5*log k) := by
    rw [radius,sqrt_le_iff,div_pow,e,one_pow]
    exact ⟨by positivity,div_le_div_of_nonneg_right (Low.frac_le h B) kp.le⟩
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add u v)
    (by norm_num : (0:ℝ) ≤ 6)) (exp_pos _).le).trans ?_
  have b : 12 ≤ exp (0.3*log k) := by linarith [h.hL,Real.add_one_le_exp (0.3*log k)]
  have a := mul_le_mul_of_nonneg_right b (exp_pos (0.2*log k)).le
  rw [← Real.exp_add,show 0.3*log k + 0.2*log k = 0.5*log k by ring] at a
  field_simp
  rw [mul_comm (log k) 0.2]
  linarith

theorem row_budget (B : Finset (Fin k)) (a : Fin k) (ha : 1-0.000001 ≤ t G a a) :
    6 * (1/(k:ℝ) + radius B) * K G a ^ 2 ≤
      10^14 * (1/(k:ℝ) + radius B) + loss G a ^ 2 := by
  have nn := add_nonneg (div_nonneg zero_le_one h.kp.le) (radius_nn B)
  have b := mul_le_mul_of_nonneg_left (K_budget G h a ha)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) nn)
  linarith only [nn,b,mul_le_mul_of_nonneg_right (budget_factor h B) (sq_nonneg (loss G a))]

#print axioms row_budget

end Cross
end Response.ERLower.Mixed
