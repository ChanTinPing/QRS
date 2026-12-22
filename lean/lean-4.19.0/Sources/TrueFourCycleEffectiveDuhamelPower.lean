module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Ring
@[expose] public section

namespace JSP960.TrueFourCycle

/-- A fixed perturbation depth absorbs the entire dimension conversion.
There is no need to let the number of signed main terms grow with n. -/
theorem effective_duhamel_power_absorbs_dimension
    {n γ K b : ℝ} {J : ℕ}
    (hn : 1≤n) (hγ : 1≤γ*(J:ℝ)) (hK : K≤n) (hb0 : 0≤b)
    (hb : b≤n^(-γ)) :
    K*b^J≤1 := by
  have hn0 : 0≤n := zero_le_one.trans hn
  calc
    K*b^J ≤ n*b^J := mul_le_mul_of_nonneg_right hK (pow_nonneg hb0 _)
    _ ≤ n*(n^(-γ))^J := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hb _) hn0
    _ = n^(1:ℝ)*n^((-γ)*(J:ℝ)) := by
      simp only [Real.rpow_one, Real.rpow_mul hn0, Real.rpow_natCast]
    _ = n^(1-γ*(J:ℝ)) := by
      rw [←Real.rpow_add (zero_lt_one.trans_le hn)]
      congr 1
      ring
    _ ≤ 1 := (Real.rpow_le_rpow_of_exponent_le hn (sub_nonpos.mpr hγ)).trans_eq
      (Real.rpow_zero n)

#print axioms effective_duhamel_power_absorbs_dimension
end JSP960.TrueFourCycle
