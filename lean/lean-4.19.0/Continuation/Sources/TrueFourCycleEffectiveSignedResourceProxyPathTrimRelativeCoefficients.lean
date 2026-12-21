module

public import TrueFourCycleEffectiveSignedResourceProxyPathTrimActualScalar
@[expose] public section

namespace JSP960.TrueFourCycle
noncomputable section

/-- Both relative costs use the same number of port occurrences;
the announced quadratic term does not consume any extra N power. -/
theorem effective_proxy_trim_relative_coefficients {k C δ : ℝ}
    (hk : 1≤k) (hC : 0≤C) (hCk : C≤k) (hδ : 0≤δ)
    (hSmall : k*δ≤1/2) :
    let ε := 2*C*δ
    (1+δ)*(ε*(1+δ)+2*δ)+δ≤13*k*δ ∧
    (1+δ)*(ε*(2+ε))+δ≤13*k*δ := by
  intro ε
  have hδk : δ≤k*δ := by simpa using mul_le_mul_of_nonneg_right hk hδ
  have hδ₁ : δ≤1 := by linarith
  have hε₀ : 0≤ε := by unfold ε; positivity
  have hεk : ε≤2*(k*δ) := by
    unfold ε
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCk (by norm_num)) hδ).trans_eq (by ring)
  have hε₁ : ε≤1 := by linarith
  have ha : ε*(1+δ)≤4*(k*δ) := by
    have H := mul_le_mul hεk (show 1+δ≤2 by linarith) (by positivity) (by positivity)
    exact H.trans_eq (by ring)
  have hb : ε*(2+ε)≤6*(k*δ) := by
    have H := mul_le_mul hεk (show 2+ε≤3 by linarith) (by positivity) (by positivity)
    exact H.trans_eq (by ring)
  have hA := mul_le_mul (show 1+δ≤2 by linarith)
    (show ε*(1+δ)+2*δ≤6*(k*δ) by linarith)
    (show 0≤ε*(1+δ)+2*δ by positivity) (by norm_num : 0≤(2:ℝ))
  have hB := mul_le_mul (show 1+δ≤2 by linarith) hb
    (show 0≤ε*(2+ε) by positivity) (by norm_num : 0≤(2:ℝ))
  constructor <;> linarith

#print axioms effective_proxy_trim_relative_coefficients
end
end JSP960.TrueFourCycle
