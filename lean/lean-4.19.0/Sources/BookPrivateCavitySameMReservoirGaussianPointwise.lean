module

public import BookPrivateCavitySameMReservoirPhase
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators Topology Interval
open Set

noncomputable def centeredCharacteristic (Z : ℂ→ℂ) (μ : ℝ) (s : ℝ) : ℂ :=
  Complex.exp (-(μ:ℂ)*Complex.I*s)*(Z (Complex.I*s)/Z 0)

noncomputable def gaussianChar (V s : ℝ) : ℝ := Real.exp (-V*s^2/2)

theorem centeredCharacteristic_gaussian_factor
    (Z : ℂ→ℂ) (hZ : Differentiable ℂ Z)
    (hN : ∀ t : ℝ,Z (Complex.I*t)≠0)
    (μ V s M : ℝ) (hs : 0≤s) (hM : 0≤M)
    (hμ : logDerivative Z 0=(μ:ℂ)) (hV : deriv (logDerivative Z) 0=(V:ℂ))
    (h : ∀ θ∈Icc 0 s,‖deriv (deriv (logDerivative Z)) (Complex.I*θ)‖≤M) :
    ∃ R : ℂ, ‖R‖≤M*s^3 ∧
      centeredCharacteristic Z μ s = (gaussianChar V s:ℂ)*Complex.exp R := by
  let R := imaginaryPhase Z s-(s:ℂ)*(μ:ℂ)*Complex.I+(s:ℂ)^2/2*(V:ℂ)
  have hR : ‖R‖≤M*s^3 := by
    have ht := imaginaryPhase_taylor Z hZ hN s M hs hM h
    simpa only [hμ,hV] using ht
  refine ⟨R,hR,?_⟩
  unfold centeredCharacteristic gaussianChar
  rw [imaginaryPhase_exact Z hZ hN,←Complex.exp_add,Complex.ofReal_exp,←Complex.exp_add]
  congr 1
  unfold R
  push_cast
  ring

theorem gaussianFactor_modulus (V s M : ℝ)
    (hSafe : M*s≤V/4) (r : ℂ) (hr : ‖r‖≤M*s^3) :
    ‖(gaussianChar V s:ℂ)*Complex.exp r‖≤Real.exp (-V*s^2/4) := by
  unfold gaussianChar
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le,
    Complex.norm_exp,←Real.exp_add,Real.exp_le_exp]
  have hRe : r.re≤‖r‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have hMul := mul_le_mul_of_nonneg_right hSafe (sq_nonneg s)
  nlinarith only [hRe,hr,hMul]

theorem gaussianFactor_distance (V s M : ℝ) (r : ℂ) (hr : ‖r‖≤M*s^3) (hSafe : M*s^3≤1) :
    ‖(gaussianChar V s:ℂ)*Complex.exp r-(gaussianChar V s:ℂ)‖≤2*M*s^3*gaussianChar V s := by
  unfold gaussianChar
  rw [←mul_sub_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]
  have h := (Complex.norm_exp_sub_one_le (hr.trans hSafe)).trans (mul_le_mul_of_nonneg_left hr (by norm_num))
  nlinarith only [mul_le_mul_of_nonneg_left h (Real.exp_pos (-V*s^2/2)).le]

end JSP960.BookPrivateCavity.SameM.Reservoir
