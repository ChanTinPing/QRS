module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
@[expose] public section

namespace Response.SATSign
open Complex
open scoped ComplexConjugate

noncomputable def spectralZ (n : ℕ) (t : ℝ) : ℂ := (n : ℂ)/2+(t : ℂ)*I

noncomputable def gammaWeight (n : ℕ) (t : ℝ) : ℝ :=
  2*‖Gamma (spectralZ n t)‖^2/(Real.pi*(n.factorial : ℝ))

theorem gammaWeight_step {n : ℕ} {t : ℝ} (hnz : spectralZ n t ≠ 0) :
    gammaWeight (n+2) t =
      (((n : ℝ)/2)^2+t^2)/((n+1 : ℕ)*(n+2 : ℕ) : ℝ) * gammaWeight n t := by
  have hz : spectralZ (n+2) t = spectralZ n t + 1 := by
    unfold spectralZ
    push_cast
    ring
  have hnorm : ‖spectralZ n t‖^2 = ((n : ℝ)/2)^2+t^2 := by
    rw [pow_two,Complex.norm_mul_self_eq_normSq]
    unfold spectralZ Complex.normSq
    simp
    ring
  have h1 : (n.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (((n+1 : ℕ)*(n+2 : ℕ) : ℕ) : ℝ) ≠ 0 := by positivity
  unfold gammaWeight
  rw [hz,Gamma_add_one _ hnz,Complex.norm_mul,mul_pow,hnorm]
  rw [show (n+2).factorial = (n+2)*(n+1)*n.factorial by
    rw [Nat.factorial_succ,Nat.factorial_succ]; ring]
  push_cast
  field_simp [Real.pi_ne_zero,h1]

private theorem gamma_first_norm (t : ℝ) :
    ‖Gamma (spectralZ 1 t)‖^2 = Real.pi / Real.cosh (Real.pi*t) := by
  let z := spectralZ 1 t
  have hconj : 1-z = conj z := by
    unfold z spectralZ
    apply Complex.ext <;> norm_num
  have hsin : Complex.sin ((Real.pi : ℂ)*z) = (Real.cosh (Real.pi*t) : ℂ) := by
    rw [show (Real.pi : ℂ)*z = (Real.pi : ℂ)/2+((Real.pi*t : ℝ) : ℂ)*I by
          unfold z spectralZ; push_cast; ring]
    rw [Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two,one_mul,zero_mul,
      add_zero,Complex.cos_mul_I,Complex.ofReal_cosh]
  have h := congrArg norm (Gamma_mul_Gamma_one_sub z)
  rw [hconj,Gamma_conj,hsin,Complex.norm_mul,Complex.norm_conj,Complex.norm_div,
    Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le,
    Real.norm_of_nonneg (Real.cosh_pos _).le] at h
  exact_mod_cast (show ‖Gamma z‖ ^ 2 = Real.pi / Real.cosh (Real.pi*t) by rw [pow_two,h])

theorem gammaWeight_one (t : ℝ) :
    gammaWeight 1 t = 2 / Real.cosh (Real.pi*t) := by
  unfold gammaWeight
  rw [gamma_first_norm]
  norm_num
  field_simp [Real.pi_ne_zero,(Real.cosh_pos _).ne']

private theorem sinh_strict_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) (by norm_num)

private theorem gamma_zero_norm {t : ℝ} (ht : 0 < t) :
    t*‖Gamma (spectralZ 0 t)‖^2 = Real.pi/Real.sinh (Real.pi*t) := by
  let z := spectralZ 0 t
  have hz : z = (t : ℂ)*I := by simp [z,spectralZ]
  have hn : z ≠ 0 := by rw [hz]; exact mul_ne_zero (by exact_mod_cast ht.ne') I_ne_zero
  have hconj : -z = conj z := by rw [hz]; simp
  have hsin : Complex.sin ((Real.pi : ℂ)*z) = (Real.sinh (Real.pi*t) : ℂ)*I := by
    rw [hz,← mul_assoc,← Complex.ofReal_mul,Complex.sin_mul_I,Complex.ofReal_sinh]
  have hs := sinh_strict_pos (mul_pos Real.pi_pos ht)
  have h := congrArg norm (Gamma_mul_Gamma_one_sub z)
  rw [show 1-z=-z+1 by ring,Gamma_add_one _ (neg_ne_zero.mpr hn), hconj, Gamma_conj,
    hsin,Complex.norm_mul,Complex.norm_mul,Complex.norm_conj,
    Complex.norm_div,Complex.norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le,
    Real.norm_of_nonneg hs.le] at h
  have hz' : ‖z‖ = t := by
    rw [hz,Complex.norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_of_nonneg ht.le]
  rw [Complex.norm_conj,hz'] at h
  calc
    _ = ‖Gamma z‖*(t*‖Gamma z‖) := by ring
    _ = _ := h

theorem gammaWeight_zero {t : ℝ} (ht : 0 < t) :
    gammaWeight 0 t = 2/(t*Real.sinh (Real.pi*t)) := by
  have h := (eq_div_iff ht.ne').2 (by simpa [mul_comm] using gamma_zero_norm ht)
  unfold gammaWeight
  rw [h]
  norm_num
  field_simp [Real.pi_ne_zero,ht.ne',(sinh_strict_pos (mul_pos Real.pi_pos ht)).ne']

theorem gammaWeight_two_origin : gammaWeight 2 0 = Real.pi⁻¹ := by
  unfold gammaWeight spectralZ
  norm_num [Complex.Gamma_one]
  field_simp [Real.pi_ne_zero]

end Response.SATSign
