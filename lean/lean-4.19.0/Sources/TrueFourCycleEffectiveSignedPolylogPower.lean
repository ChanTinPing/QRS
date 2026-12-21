module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Real Asymptotics
open scoped Topology
noncomputable section

theorem effective_signed_polylog_below_power (J : ℕ) {v : ℝ} (hv : 0<v) :
    ∀ᶠ N : ℕ in atTop,2*(J:ℝ)*(1+20*Real.log (N:ℝ))^J+2≤(N:ℝ)^v := by
  let c : ℝ := 2*(J:ℝ)*21^J+2
  have hc : 0<c := by unfold c; positivity
  have h0 := (isLittleO_log_rpow_rpow_atTop (r:=(J:ℝ)) hv).bound (one_div_pos.mpr hc)
  have hCast := (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ=>(N:ℝ)) atTop atTop)
  filter_upwards [hCast.eventually h0, hCast.eventually (tendsto_log_atTop.eventually_ge_atTop 1),
    eventually_ge_atTop (1:ℕ)] with N hBound hLog hN
  have hN₀ : (0:ℝ)≤N := by positivity
  have hL : 0≤Real.log (N:ℝ) := zero_le_one.trans hLog
  have hL₁ : 1≤(Real.log (N:ℝ))^J := one_le_pow₀ hLog
  have hL₂ := pow_le_pow_left₀ (show 0≤1+20*Real.log (N:ℝ) from by positivity)
    (show 1+20*Real.log (N:ℝ)≤21*Real.log (N:ℝ) from by linarith only [hLog]) J
  have hM := mul_le_mul_of_nonneg_left hL₂ (show 0≤2*(J:ℝ) from by positivity)
  have hB : (Real.log (N:ℝ))^J≤(1/c)*(N:ℝ)^v := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL _),Real.norm_of_nonneg (Real.rpow_nonneg hN₀ _),
      Real.rpow_natCast] at hBound
    exact hBound
  calc
    _ ≤ c*(Real.log (N:ℝ))^J := by
      rw [mul_pow] at hM
      unfold c
      nlinarith only [hL₁,hM]
    _ ≤ c*((1/c)*(N:ℝ)^v) := mul_le_mul_of_nonneg_left hB hc.le
    _ = _ := by field_simp

#print axioms effective_signed_polylog_below_power
end
end JSP960.TrueFourCycle
