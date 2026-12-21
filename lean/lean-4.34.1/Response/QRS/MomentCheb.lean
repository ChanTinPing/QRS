module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.Algebra.Polynomial.Inductions
@[expose] public section

namespace Response.QRS
open Polynomial

noncomputable def chebNumerator (k : ℕ) (b : ℝ) : ℝ[X] :=
  1-(Chebyshev.T ℝ (k:ℤ)).comp (1-C (2/b)*X)

noncomputable def chebResidual (k : ℕ) (b : ℝ) : ℝ[X] :=
  C (b/(2*(k:ℝ)^2))*(chebNumerator k b).divX

noncomputable def chebApprox (k : ℕ) (b : ℝ) : ℝ[X] :=
  (1-chebResidual k b).divX

theorem chebNumerator_eval_zero (k : ℕ) (b : ℝ) :
    (chebNumerator k b).eval 0=0 := by
  simp [chebNumerator,eval_comp,Chebyshev.T_eval_one]

theorem eval_zero_divX (p : ℝ[X]) : p.divX.eval 0=p.derivative.eval 0 := by
  simp only [← coeff_zero_eq_eval_zero,coeff_divX,coeff_derivative,Nat.cast_zero,zero_add,mul_one]

theorem chebResidual_eval_zero {k : ℕ} (hk : 0<k) {b : ℝ} (hb : 0<b) :
    (chebResidual k b).eval 0=1 := by
  have hk' : (k:ℝ)≠0 := (show 0<(k:ℝ) by exact_mod_cast hk).ne'
  simp only [chebResidual,eval_mul,eval_C,eval_zero_divX,chebNumerator,
    derivative_sub,derivative_one,derivative_comp,derivative_C_mul_X,sub_zero,
    eval_sub,eval_zero,eval_mul,eval_comp,eval_one,eval_C,eval_X,mul_zero,
    Chebyshev.derivative_T_eval_one,Int.cast_natCast]
  field_simp [hk',hb.ne']; ring

theorem chebApprox_relation {k : ℕ} (hk : 0<k) {b : ℝ} (hb : 0<b) (s : ℝ) :
    s*(chebApprox k b).eval s=1-(chebResidual k b).eval s := by
  have h := congrArg (eval s) (X_mul_divX_add (1-chebResidual k b))
  have h₀ : (1-chebResidual k b).coeff 0=0 := by
    rw [coeff_zero_eq_eval_zero,eval_sub,eval_one,chebResidual_eval_zero hk hb,sub_self]
  simpa only [chebApprox,eval_add,eval_mul,eval_X,eval_C,eval_sub,eval_one,h₀,add_zero] using h

theorem chebResidual_scaled {k : ℕ} {b : ℝ} (s : ℝ) :
    s*(chebResidual k b).eval s=b/(2*(k:ℝ)^2)*(1-(Chebyshev.T ℝ (k:ℤ)).eval (1-2/b*s)) := by
  have h := congrArg (eval s) (X_mul_divX_add (chebNumerator k b))
  simp only [eval_add,eval_mul,eval_X,eval_C,coeff_zero_eq_eval_zero,chebNumerator_eval_zero,add_zero] at h
  simp only [chebResidual,eval_mul,eval_C,mul_left_comm s]
  rw [h]
  simp only [chebNumerator,eval_sub,eval_one,eval_comp,eval_mul,eval_C,eval_X]

theorem chebResidual_mass {k : ℕ} (hk : 0<k) {b s : ℝ} (hb : 0<b)
    (hs : 0≤s) (hsb : s≤b) :
    0≤s*(chebResidual k b).eval s ∧ s*(chebResidual k b).eval s≤b/(k:ℝ)^2 := by
  have hk' : 0<(k:ℝ)^2 := sq_pos_of_pos (by exact_mod_cast hk)
  have h : |1-2/b*s|≤1 := by
    rw [abs_le]
    rw [div_mul_eq_mul_div]
    constructor <;> [apply le_sub_iff_add_le'.2; apply sub_le_self]
    · have H : 2*s/b≤2 := (div_le_iff₀ hb).2 (by linarith)
      linarith
    · positivity
  obtain ⟨hl,hu⟩ := abs_le.1 (Chebyshev.abs_eval_T_real_le_one (k:ℤ) h)
  rw [chebResidual_scaled]
  constructor
  · exact mul_nonneg (by positivity) (by linarith)
  · calc
      _ ≤ b/(2*(k:ℝ)^2)*2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = b/(k:ℝ)^2 := by ring

theorem chebResidual_nonneg {k : ℕ} (hk : 0<k) {b s : ℝ} (hb : 0<b)
    (hs : 0≤s) (hsb : s≤b) : 0≤(chebResidual k b).eval s := by
  rcases hs.eq_or_lt with he|hp
  · rw [← he,chebResidual_eval_zero hk hb]; norm_num
  · exact nonneg_of_mul_nonneg_right (chebResidual_mass hk hb hs hsb).1 hp

theorem chebApprox_degree {k : ℕ} (hk : 2≤k) (b : ℝ) :
    (chebApprox k b).natDegree≤k-2 := by
  have h₀ : (1-C (2/b)*X : ℝ[X]).natDegree≤1 := by
    refine (natDegree_sub_le _ _).trans ?_
    simp only [natDegree_one,zero_le,max_eq_right]
    exact (natDegree_C_mul_le _ _).trans_eq natDegree_X
  have h₁ : (chebNumerator k b).natDegree≤k := by
    unfold chebNumerator
    refine (natDegree_sub_le _ _).trans ?_
    simp only [natDegree_one,zero_le,max_eq_right]
    exact natDegree_comp_le.trans (by rw [Chebyshev.natDegree_T,Int.natAbs_natCast]; simpa using Nat.mul_le_mul_left k h₀)
  have h₂ : (chebResidual k b).natDegree≤k-1 := by
    unfold chebResidual
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega)
  unfold chebApprox
  rw [natDegree_divX_eq_natDegree_tsub_one]
  have := (natDegree_sub_le (1:ℝ[X]) (chebResidual k b)).trans
    (show max (1:ℝ[X]).natDegree (chebResidual k b).natDegree≤k-1 from max_le (by simp) h₂)
  omega

end Response.QRS
