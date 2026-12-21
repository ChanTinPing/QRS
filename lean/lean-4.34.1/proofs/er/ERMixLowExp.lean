module

public import ERMixLowGamma
@[expose] public section

/-! Explicit surplus for exponential remainders. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical

variable {k : ℕ} {d : ℝ} (G : Chart.Grid k)
open Real
namespace Low
variable (h : Scale k d) (B : Finset (Fin k))

def W (k : ℕ) := exp (0.01*log k)
theorem W_pos : 0 < W k := exp_pos _

theorem small_t {a b : Fin k} (ha : t G a a ≤ 0.000001) (hb : t G b b ≤ 0.000001) :
    t G a b ≤ 0.000001 := by
  have q := (t_sq G a b).trans (mul_le_mul ha hb (t_nn G b b) (by norm_num))
  nlinarith

theorem exp_lin {x : ℝ} : exp x ≤ 1 + x * exp x := by
  have p := mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) (exp_pos x).le
  rw [← Real.exp_add,add_neg_cancel,exp_zero] at p
  linarith

theorem exp_quad {x : ℝ} (hx : x ≤ 0.01*log k) (l : 0 ≤ log k) :
    exp x ≤ 1 + x + W k * x^2 := by
  by_cases hp : 0 ≤ x
  · have hu : exp x ≤ W k := exp_le_exp.mpr hx
    have b := (exp_lin (x:=x)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu hp))
    nlinarith only [mul_le_mul_of_nonneg_left b hp,exp_lin (x:=x)]
  have w : 1 ≤ W k := one_le_exp_iff.mpr (by linarith)
  nlinarith only [mul_le_mul_of_nonpos_left (add_one_le_exp x) (le_of_not_ge hp),
    exp_lin (x:=x),mul_le_mul_of_nonneg_right w (sq_nonneg x)]

include h

theorem rate : d/(k:ℝ) ≤ 2*log k := (div_le_iff₀ h.kp).mpr (by linarith [h.hi])

theorem rate_floor : 1.99999*log k ≤ d/(k:ℝ) :=
  (le_div_iff₀ h.kp).mpr (by linarith [h.min])

theorem under : 10^8 * (log k)^2 * W k / k ≤ exp (-0.9*log k) := by
  rw [div_le_iff₀ h.kp]
  refine (mul_le_mul_of_nonneg_right h.exp W_pos.le).trans ?_
  conv_rhs => rhs; rw [← h.exp_log]
  rw [W,← Real.exp_add,← Real.exp_add]
  exact exp_le_exp.mpr (by linarith [h.Lpos])

theorem tiny : 10^8 * (log k)^2 * W k / k ≤ 1 :=
  (under h).trans (exp_le_one_iff.mpr (by linarith [h.Lpos]))

theorem small_gamma {a b : Fin k} (ht : t G a b ≤ 0.000001) :
    d / k * gamma G a b ≤ 0.01 * log k :=
  (mul_le_mul_of_nonneg_left (gamma_le G h a b) (div_nonneg h.pos.le h.kp.le)).trans
    ((mul_le_mul (rate h) (mul_le_mul_of_nonneg_left ht (by norm_num))
      (mul_nonneg (by norm_num) (t_nn G a b)) (by linarith [h.Lpos])).trans (by linarith [h.Lpos]))

theorem E_AA (a b : Fin k) :
    E G d (fun s => A G a s * A G b s) = exp (d / k * (t G a b - 2*r G)) := by
  have eq : (fun s => A G a s * A G b s) = product G
      (fun z => 1 - (P G a z + P G b z) + P G a z * P G b z) := by
    funext s
    unfold A product
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun _ _ => by ring
  rw [eq,E_prod,Probe.add,avg_sub,Probe.add,avg_const,avg_P,avg_P,t,r]
  have kp := h.kp
  congr 1
  field_simp
  ring

theorem miss_rate (hw : avg G.u G.bare ≤ 1/((k:ℝ)-1)) (a b : Fin k) (m : ℕ)
    (ha : 2*t G a b + (m:ℝ) ≤ 4.00001) :
    E G d (fun s => A G a s * A G b s) ≤ W k / (k:ℝ)^m := by
  rw [E_AA G h,div_eq_mul_inv (W k)]
  have e : ((k:ℝ)^m)⁻¹ = exp (-(m:ℝ) * log k) := by
    rw [neg_mul,Real.exp_neg,Real.exp_natCast_mul,h.exp_log]
  rw [e,W,← Real.exp_add]
  apply exp_le_exp.mpr
  have u := mul_le_mul_of_nonneg_right (rate h) (t_nn G a b)
  have v := mul_le_mul (rate_floor h) (h.r_min G hw) (by norm_num) (div_nonneg h.pos.le h.kp.le)
  linarith only [u,v,mul_le_mul_of_nonneg_right ha h.Lpos.le,h.Lpos]

#print axioms miss_rate

end Low
end Response.ERLower.Mixed
