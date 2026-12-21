module

public import ERMixSelf
@[expose] public section

/-! Uniform first and second log moments of the tilted input.
The upper bound on the first moment retains the exact gain. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical
open Response.ER.Reverse (avg_sub avg_right)
open Real
variable {k : ℕ} {d : ℝ} (G : Chart.Grid k) (w : Scale k d)

theorem weighted_log_sq {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 2) :
    x * log x ^ 2 ≤ 4 * (x-1)^2 := by
  rcases hx.1.eq_or_lt with e|e
  · rw [←e]; norm_num
  rcases le_total 1 x with h|h
  · have s := pow_le_pow_left₀ (log_nonneg h) (log_le_sub_one_of_pos e) 2
    exact mul_le_mul (hx.2.trans (by norm_num)) s (sq_nonneg _) (by norm_num)
  · have sp := sqrt_pos.mpr e
    have se := sq_sqrt e.le
    have v := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos sp) sp.le
    rw [mul_sub,mul_one,mul_inv_cancel₀ sp.ne',log_sqrt e.le] at v
    have u : √x ≤ 1 := sqrt_le_one.mpr h
    have m : √x * (-log x) ≤ 2*(1-x) := by
      nlinarith [mul_le_of_le_one_right sp.le u]
    have q := pow_le_pow_left₀ (mul_nonneg sp.le (neg_nonneg.mpr (log_nonpos e.le h))) m 2
    rw [mul_pow,se,neg_sq] at q
    linarith

include w
theorem rel_range (a : Fin k) (z : G.D × G.X) :
    rel G a z ∈ Set.Icc (0:ℝ) 2 := by
  rw [rel]
  refine ⟨div_nonneg (sub_nonneg.mpr (P_unit G a z).2) (p_survive G w z).le,
    (div_le_iff₀ (p_survive G w z)).mpr ?_⟩
  linarith [p_le_half G w z,(P_unit G a z).1]

theorem rel_sq (a : Fin k) (z : G.D × G.X) :
    rel G a z * log (rel G a z)^2 ≤ 32*(P G a z + p G z) := by
  apply (weighted_log_sq (rel_range G w a z)).trans
  have e : rel G a z - 1 = (p G z - P G a z) / (1 - p G z) := by
    have hp := p_survive G w z
    unfold rel
    field_simp
    ring
  rw [e,div_pow,←mul_div_assoc,div_le_iff₀ (sq_pos_of_pos (p_survive G w z))]
  obtain ⟨l,u⟩ := P_unit G a z
  have n := (p_unit G z).1
  have c := p_le_half G w z
  have b : 1/4 ≤ (1-p G z)^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left b (add_nonneg l n),sq_nonneg (P G a z + p G z)]

theorem rel_mass (a : Fin k) (z : G.D × G.X) :
    entropyMass (rel G a z) ≤
      gain (P G a z) - P G a z + (1+6/(k:ℝ))*p G z := by
  have hp := p_survive G w z
  obtain ⟨l,u⟩ := P_unit G a z
  have n := (p_unit G z).1
  have c := p_le_half G w z
  have q : entropyMass (1-P G a z) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr u) (log_nonpos (sub_nonneg.mpr u) (sub_le_self _ l))
  have d1 : -log (1-p G z) ≤ p G z / (1-p G z) := by
    have t := one_sub_inv_le_log_of_pos hp
    rw [show p G z/(1-p G z) = (1-p G z)⁻¹-1 by field_simp; ring]
    linarith
  have d2 := mul_le_mul_of_nonneg_left d1 (sub_nonneg.mpr u)
  have d3 := mul_le_of_le_one_left (div_nonneg n hp.le) (sub_le_self 1 l)
  have d4 := mul_nonpos_of_nonneg_of_nonpos n q
  have d5 : 1/(1-p G z) ≤ (1+6/(k:ℝ))*(1-p G z) := by
    apply (p_ratio G w z).trans
    have e : 1/(k:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith [w.huge])
    have b := (p_unit G z).2
    simp only [div_eq_mul_inv] at e b ⊢
    nlinarith [mul_nonneg n (sub_nonneg.mpr e)]
  have d6 := mul_le_mul_of_nonneg_right d5 n
  rw [div_mul_eq_mul_div,one_mul] at d6
  rw [← mul_le_mul_iff_right₀ hp,rel,mass_div _ hp,gain]
  linarith only [d2,d3,d4,d6]

#print axioms rel_mass
end Response.ERLower.Mixed
