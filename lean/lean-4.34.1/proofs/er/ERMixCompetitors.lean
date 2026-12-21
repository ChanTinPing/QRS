module

public import ERMixRate
public import ERMixLowScatter
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
@[expose] public section

/-! A chord estimate controls the full row of competing likelihoods. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical
open Response.ER.Reverse (avg_sub avg_right)
open Real
variable {k : ℕ} {d : ℝ} (G : Chart.Grid k) (w : Scale k d)

include w
theorem tilt_pair (a b : Fin k) (hab : a ≠ b) :
    E G d (fun s => L G a s * L G b s) ≤ 2 + 4*(k:ℝ)*t G a b := by
  have n := t_nn G a b
  have h : 2 * t G a b ≤ 1 := by linarith [t_half G w.hk a b hab]
  have e := Low.gamma_cov G w a b
  rw [cov_eq,abs_le] at e
  have y : Low.gamma G a b ≤ t G a b + 16/(k:ℝ) := by linarith [e.2,(beta_unit G w.hk).1]
  have q := (mul_le_mul_of_nonneg_left y (div_nonneg w.pos.le w.kp.le)).trans
    (mul_le_mul_of_nonneg_right (Low.rate w) (add_nonneg n (by positivity)))
  rw [Low.E_LL G w]
  have f : d / k * Low.gamma G a b ≤ 32*(log k/k) + 2*t G a b * log k := by
    simp only [div_eq_mul_inv] at q ⊢
    linarith
  refine (exp_le_exp.mpr f).trans ?_
  rw [Real.exp_add]
  have c : exp ((1-2*t G a b)*0 + 2*t G a b * log k) ≤
      (1-2*t G a b)*exp 0 + 2*t G a b * exp (log k) :=
    convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (log k)) (sub_nonneg.mpr h)
      (by positivity) (by ring)
  rw [mul_zero,zero_add,exp_zero,w.exp_log] at c
  have bnd := exp_small w (show 32*(log k/k) ≤ 100*(log k/k) by
    linarith [div_nonneg w.Lpos.le w.kp.le])
  exact (mul_le_mul bnd c (exp_pos _).le (by norm_num)).trans (by linarith)

theorem tilt_row (a : Fin k) :
    E G d (fun s => L G a s * (∑ b ∈ univ.erase a, L G b s)) ≤ 6*(k:ℝ) := by
  simp only [mul_sum]
  rw [E_sum w.pos.le _ (u := fun b s => L G a s * L G b s)
    fun b _ => (ok_L G a).mul (ok_L G b)]
  refine (sum_le_sum fun b hb => tilt_pair G w a b (Ne.symm (mem_erase.mp hb).1)).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ =>
    add_nonneg (by norm_num) (mul_nonneg (by positivity) (t_nn G a b))).trans ?_
  rw [sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left (t_row G w.hk a) w.kp.le]

#print axioms tilt_row
end Response.ERLower.Mixed
