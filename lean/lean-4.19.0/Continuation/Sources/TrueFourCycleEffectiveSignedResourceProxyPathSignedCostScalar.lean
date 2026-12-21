module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedCommonTotalNorm
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedIndependentLength
public import TrueFourCycleEffectiveSignedResourceProxyPathPolylogScale
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset
open scoped Classical BigOperators Topology
noncomputable section

/-- A fixed polynomial in the log horizon and retained length is free at
any further positive power. The (n^{3/4}) chord bill is in raw clock
units and must first be compared to (D Q), not to (Q). -/
theorem effective_proxy_signed_success_cost {v η : ℝ} (_hv : 0≤v) (hη : 0<η)
    (C : ℝ) (j : ℕ) (hC : 0≤C) :
    ∀ᶠ n : ℕ in atTop,∀ D U Z : ℝ,
      1≤D → D⁻¹≤2*Real.exp (-U) →
      Z≤(n:ℝ)^(1+v)*(C*(1+20*Real.log (n:ℝ))^j)*D*Real.exp (-U)+(n:ℝ)^(3/4:ℝ) →
      Z≤((n:ℝ)^(1+v+η)+2*(n:ℝ))*D*Real.exp (-U) := by
  filter_upwards [eventually_ge_atTop (1:ℕ),
    effective_proxy_fixed_polylog_below_small_power C j hη hC] with n hn hLog
  intro D U Z hD hInv hZ
  have hN : (1:ℝ)≤n := by exact_mod_cast hn
  have hN₀ : 0<(n:ℝ) := zero_lt_one.trans_le hN
  have hD₀ : 0<D := zero_lt_one.trans_le hD
  have hP : 1≤2*D*Real.exp (-U) := by
    have H := mul_le_mul_of_nonneg_left hInv hD₀.le
    rw [mul_inv_cancel₀ hD₀.ne'] at H
    exact H.trans_eq (by ring)
  have hCrd : (n:ℝ)^(3/4:ℝ)≤2*(n:ℝ)*D*Real.exp (-U) := by
    calc
      _ ≤ (n:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
      _ = (n:ℝ) := Real.rpow_one _
      _ ≤ (n:ℝ)*(2*D*Real.exp (-U)) := le_mul_of_one_le_right hN₀.le hP
      _ = _ := by ring
  have hPwr : (n:ℝ)^(1+v)*(C*(1+20*Real.log (n:ℝ))^j) ≤ (n:ℝ)^(1+v+η) := by
    rw [Real.rpow_add hN₀ (1+v) η]
    exact mul_le_mul_of_nonneg_left hLog (Real.rpow_nonneg hN₀.le _)
  exact (hZ.trans (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPwr hD₀.le)
      (Real.exp_nonneg _)) hCrd)).trans_eq (by ring)

#print axioms effective_proxy_signed_success_cost
end
end JSP960.TrueFourCycle
