module

public import ERMixLowScatter
public import ERMixLowSquare
public import ERMixLowExp
@[expose] public section

/-! First and second order expansions of the Poisson likelihood
moment for the whole low block. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical

variable {k : ℕ} {d : ℝ} (G : Chart.Grid k)
open Real
namespace Low
variable (h : Scale k d) (B : Finset (Fin k))

variable (hB : ∀ a ∈ B, t G a a ≤ 0.000001)
include h

theorem gamma_sq_sum :
    ∑ a ∈ B, ∑ b ∈ B, gamma G a b ^ 2 ≤ 2*Q G B + 512 := by
  have e (a b : Fin k) :
      gamma G a b ^ 2 ≤ 2 * cov G a b ^ 2 + 2 * (16/(k:ℝ))^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (gamma_cov G h a b) 2
    rw [sq_abs] at hh
    nlinarith only [hh,sq_nonneg (gamma G a b - 2*cov G a b)]
  refine (sum_le_sum (s:=B) fun a _ => sum_le_sum (s:=B) fun b _ => e a b).trans ?_
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Q]
  apply add_le_add le_rfl
  have f : frac B ^ 2 ≤ 1 := by nlinarith [frac_nn B,frac_le h B]
  calc
    _ = 512*frac B ^ 2 := by unfold frac; ring
    _ ≤ 512 := by linarith

include hB

theorem R_second :
    E G d (fun s => R G B s ^ 2) ≤ frac B ^ 2 + frac B * (8*log k * W k / k) := by
  have row (a) (ha : a ∈ B) :
      ∑ b ∈ B, exp (d/k * gamma G a b) ≤ (B.card:ℝ) + 8*log k*W k := by
    have e (b) (hb : b ∈ B) :
        exp (d/k * gamma G a b) ≤ 1 + (8*log k*W k) * t G a b := by
      let x := d/k * gamma G a b
      have y : x ≤ 8*log k*t G a b := by
        exact (mul_le_mul_of_nonneg_left (gamma_le G h a b) (div_nonneg h.pos.le h.kp.le)).trans
          ((mul_le_mul_of_nonneg_right (rate h) (mul_nonneg (by norm_num) (t_nn G a b))).trans_eq (by ring))
      have hx : exp x ≤ W k := exp_le_exp.mpr (small_gamma G h (small_t G (hB a ha) (hB b hb)))
      have nn := t_nn G a b
      have l := h.Lpos
      exact (exp_lin (x:=x)).trans (add_le_add le_rfl
        ((mul_le_mul y hx (exp_pos _).le (by positivity)).trans_eq (by ring)))
    refine (sum_le_sum e).trans ?_
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum]
    have hp := W_pos (k:=k)
    have hl := h.Lpos
    exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity)
      ((sum_le_sum_of_subset_of_nonneg (subset_univ B) fun b _ _ => t_nn G a b).trans (t_row G h.hk a)))
  rw [E_R_sq G h B]
  refine (div_le_div_of_nonneg_right (sum_le_sum row) (sq_nonneg _)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,frac]
  ring

theorem R_variance (hw : avg G.u G.bare ≤ 1/((k:ℝ)-1)) :
    V G B d (R G B) ≤
      32 * log k / k * (1-frac B+1/k) +
      4*(log k)^2*W k / (k:ℝ)^2 * (2*Q G B+512) := by
  let a := d/(k:ℝ)
  have point (i) (hi : i ∈ B) (j) (hj : j ∈ B) :
      exp (d/k * gamma G i j) ≤ 1 + a * gamma G i j + (W k * a^2) * gamma G i j ^ 2 := by
    rw [mul_assoc (W k),← mul_pow]
    exact exp_quad (small_gamma G h (small_t G (hB i hi) (hB j hj))) h.Lpos.le
  have bd := sum_le_sum (s:=B) fun i hi => sum_le_sum (s:=B) (point i hi)
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at bd
  rw [V_eq G h B (ok_R G B) (E_R G h B),E_R_sq G h B]
  have kn := h.kp
  have l := h.Lpos
  have w := W_pos (k:=k)
  have an : 0 ≤ a := div_nonneg h.pos.le kn.le
  have d1 : 0 ≤ 1-frac B+1/k := add_nonneg (sub_nonneg.mpr (frac_le h B)) (by positivity)
  have hh := (mul_le_mul_of_nonneg_left (gamma_sum G h B hw) an).trans
    (mul_le_mul_of_nonneg_right (rate h) (by positivity))
  have hQ := Q_nn G B
  have hh' := (mul_le_mul_of_nonneg_left (gamma_sq_sum G h B)
    (mul_nonneg w.le (sq_nonneg a))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ an (rate h) 2) w.le) (by positivity))
  exact (sub_le_sub (div_le_div_of_nonneg_right
    (bd.trans (add_le_add (add_le_add le_rfl hh) hh')) (sq_nonneg (k:ℝ))) (le_refl (frac B ^ 2))).trans_eq
      (by unfold frac; field_simp; ring)

#print axioms R_variance

end Low
end Response.ERLower.Mixed
