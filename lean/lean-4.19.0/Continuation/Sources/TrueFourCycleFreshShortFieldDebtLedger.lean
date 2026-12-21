module

public import TrueFourCycleFreshShortBackwardsIntegratedDebt
public import TrueFourCycleIndependentOffShortNativeGridPower
@[expose] public section

namespace JSP960.TrueFourCycle
noncomputable section

/-- Frozen-host scalar checkpoint for the short signed field. The
ordinary field uses the signed semigroup, and the two removal errors
are paid separately against the absolute clock growth. -/
theorem off_fresh_short_field_paid_scalar
    (J field q0 h S P M W δ : ℝ)
    (hh : 1≤h) (hM : 0≤M) (hW : 0≤W)
    (hq : 0≤q0) (hδ : 0≤δ ∧ δ≤1) (hf : 0≤field)
    (hJ : |J|≤q0*(P*S*field +
      field*(M/h)*(2*(1+δ))*Real.exp 1*(1+2*h)*S^2 +
        W*δ*(1+2*h)*field)) :
    |J|≤q0*field*(P*S+12*M*Real.exp 1*S^2+3*W*δ*h) := by
  have hh' : 0<h := by linarith
  have hH : (1+2*h)/h≤3 := (div_le_iff₀ hh').mpr (by linarith)
  have hD : (2*(1+δ))≤4 := by linarith only [hδ.2]
  have hF : (M/h)*(2*(1+δ))*Real.exp 1*(1+2*h)*S^2≤
      12*M*Real.exp 1*S^2 := by
    calc
      _ = (((1+2*h)/h)*(2*(1+δ)))*(M*Real.exp 1*S^2) := by ring
      _ ≤ (3*4)*(M*Real.exp 1*S^2) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hH hD (mul_nonneg (by norm_num) (by linarith only [hδ.1])) (by norm_num)) (by positivity)
      _ = _ := by ring
  have hTime : W*δ*(1+2*h)*field≤field*(3*W*δ*h) := by
    have hh₁ : 1+2*h≤3*h := by linarith
    calc
      _ ≤ W*δ*(3*h)*field := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hh₁ (mul_nonneg hW hδ.1)) hf
      _ = _ := by ring
  rw [mul_assoc q0 field]
  refine hJ.trans (mul_le_mul_of_nonneg_left ?_ hq)
  have hF' := mul_le_mul_of_nonneg_left hF hf
  nlinarith only [hF',hTime]

end
end JSP960.TrueFourCycle
