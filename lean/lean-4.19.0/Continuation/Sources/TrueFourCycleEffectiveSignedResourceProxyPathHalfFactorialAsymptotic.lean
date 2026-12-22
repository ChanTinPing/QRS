module

public import TrueFourCycleEffectiveSignedResourceProxyPathHalfFactorialTail
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Filter
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 4000000 in
/-- Explicit positive earliest log² cut: by choosing its constant
large enough, the half-factorial and even/odd classes pay any
polynomial loss. Uniform over finite length rosters and the
normalized positive base z. -/
theorem effective_proxy_half_factorial_tail_eventually (C B : ℝ) (hC : 1≤C) :
    ∀ᶠ n : ℕ in atTop,∀ (A : Finset ℕ) (z : ℝ),1≤z→z≤C*Real.log (n:ℝ)→
      (∀ j∈A,⌈((2*C^2+1)/Real.log 2)*(Real.log (n:ℝ))^2⌉₊≤j/2) →
      (∑ j∈A,z^j/((j/2).factorial:ℝ))≤(n:ℝ)^(-B) := by
  have hLog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop
    (max 1 (B+2))
  have hnC := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (2*C)
  filter_upwards [hLog,hnC,eventually_ge_atTop (2:ℕ)] with n hl hnC hN
  intro A z hz hZ hA
  let x := Real.log (n:ℝ)
  let d := ⌈((2*C^2+1)/Real.log 2)*x^2⌉₊
  have hn : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hx₀ : 0≤x := zero_le_one.trans ((le_max_left _ _).trans hl)
  have hxB : B+2≤x := (le_max_right _ _).trans hl
  have hℓ : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hd : ((2*C^2+1)/Real.log 2)*x^2≤(d:ℝ) := Nat.le_ceil _
  have h₁ : (2*C^2+1)*x^2≤(d:ℝ)*Real.log 2 := by
    have H := mul_le_mul_of_nonneg_right hd hℓ.le
    have hEq : ((2*C^2+1)/Real.log 2)*x^2*Real.log 2=(2*C^2+1)*x^2 := by
      field_simp [hℓ.ne']
    exact hEq ▸ H
  have h₂ : z^2≤(C*x)^2 := by exact pow_le_pow_left₀ (by linarith) hZ 2
  have hExp : 2*z^2-(d:ℝ)*Real.log 2≤-(B+2)*x := by
    have H := mul_le_mul_of_nonneg_right hxB hx₀
    nlinarith only [h₁,h₂,H]
  have hNlog : x≤(n:ℝ) := by
    exact (Real.log_le_sub_one_of_pos hn).trans (by linarith)
  have hBig : 2*z≤(n:ℝ)^2 := by
    have H := mul_le_mul_of_nonneg_left hNlog (by linarith : 0≤C)
    have H' := mul_le_mul_of_nonneg_right hnC hn.le
    nlinarith only [hZ,H,H']
  have H := effective_proxy_half_factorial_tail A hz d hA
  refine H.trans ?_
  calc
    _ = (2*z)*Real.exp (2*z^2-(d:ℝ)*Real.log 2) := by
      rw [Real.exp_sub,Real.exp_natCast_mul,Real.exp_log (by norm_num : 0<(2:ℝ))]
      ring
    _ ≤ (n:ℝ)^2*Real.exp (-(B+2)*x) := mul_le_mul hBig (Real.exp_le_exp.mpr hExp)
      (Real.exp_nonneg _) (by positivity)
    _ = _ := by
      rw [←Real.rpow_natCast,Real.rpow_def_of_pos hn,Real.rpow_def_of_pos hn]
      unfold x
      rw [←Real.exp_add]
      congr 1
      push_cast
      ring

#print axioms effective_proxy_half_factorial_tail_eventually
end
end JSP960.TrueFourCycle
