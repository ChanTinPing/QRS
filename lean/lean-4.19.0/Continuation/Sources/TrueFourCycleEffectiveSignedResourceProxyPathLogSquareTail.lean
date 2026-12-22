module

public import TrueFourCycleEffectiveSharedFactorFactorialTail
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter
open scoped Topology
noncomputable section

/-- On an O(log n) phase horizon, the positive absolute ordered tail
above (log n)^2 is smaller than every fixed power. This lemma is used
*before* replacing per-core private profiles by the common field.
A coarse constant per transition is permitted only in this tail. -/
theorem effective_proxy_log_square_phase_tail
    (A B : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ M : ℕ,(Real.log (n:ℝ))^2≤M →
      Real.exp (A*Real.log (n:ℝ))/(2:ℝ)^M≤(n:ℝ)^(-B) := by
  have hL : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hLog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ),
    hLog.eventually_ge_atTop (max 0 ((A+B)/Real.log 2))] with n hn hN M hM
  have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  let x := Real.log (n:ℝ)
  have hx : 0≤x := (le_max_left _ _).trans hN
  have hAx : A+B≤x*Real.log 2 :=
    (div_le_iff₀ hL).mp ((le_max_right _ _).trans hN)
  have hQuad : (A+B)*x≤(M:ℝ)*Real.log 2 := by
    calc
      _ ≤ (x*Real.log 2)*x := mul_le_mul_of_nonneg_right hAx hx
      _ = x^2*Real.log 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hM hL.le
  change Real.exp (A*x)/(2:ℝ)^M≤(n:ℝ)^(-B)
  rw [←Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : 0<(2:ℝ)),
    Real.rpow_def_of_pos hn',←Real.exp_sub]
  exact Real.exp_le_exp.mpr (by unfold x at *;nlinarith only [hQuad])

#print axioms effective_proxy_log_square_phase_tail
end
end JSP960.TrueFourCycle
