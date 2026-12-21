module

public import TrueFourCycleEffectiveSignedResourceProxyPathMixedRankCoefficients
public import TrueFourCycleEffectiveSignedResourceProxyPathMixedRetainedSize
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter
open scoped Topology
noncomputable section

/-- Both signed-slot coefficients fit one power after absorption of the
paid trim and tetra rosters. This does not change their time-dependent
physical Q factors. -/
theorem effective_proxy_signed_rank_coefficients {v : ℝ} (hv : 0<v) (s : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ D : ℝ,0<D →
      let c := effectiveProxyNativeShortCoefficient
      let H := (n:ℝ)^(1+2*v)+2*(n:ℝ)
      let P := (4*c+4)*(1+Real.log (n:ℝ))^4
      let Z := 4*(1+(s:ℝ)*10^s)
      let Y := (n:ℝ)^v*(n:ℝ)
      let X := P*Z*Y*D
      let L := ((effectiveProxyMixedRetainedLengths n).card:ℝ)
      (4*H+12*L*X/D+5376*Y+9≤(n:ℝ)^(1+3*v)) ∧
      (H+3*L*X/D+1536*Y+9≤(n:ℝ)^(1+3*v)) := by
  let c := effectiveProxyNativeShortCoefficient
  let Z := 4*(1+(s:ℝ)*10^s)
  let C := 5397+12*c*(4*c+4)*Z
  have hc : 0≤c := effective_proxy_native_short_coefficient_nonneg
  have hC : 0≤C := by unfold C Z; positivity
  filter_upwards [eventually_ge_atTop (1:ℕ),
    effective_proxy_fixed_polylog_below_small_power C 6 hv hC] with n hn hPow
  intro D hD c' H P Z' Y X L
  let W := c*(1+Real.log (n:ℝ))^2
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := zero_lt_one.trans_le hn1
  let x := 1+Real.log (n:ℝ)
  let z := 1+20*Real.log (n:ℝ)
  let N := (n:ℝ)^(1+2*v)
  have hLog := Real.log_nonneg hn1
  have hx : 1≤x := by unfold x; linarith
  have hXz : x≤z := by unfold x z; linarith
  have hX6 : x^6≤z^6 := pow_le_pow_left₀ (zero_le_one.trans hx) hXz _
  have hZ6 : 1≤z^6 := one_le_pow₀ (hx.trans hXz)
  have hnN : (n:ℝ)≤N := by
    have H' := Real.rpow_le_rpow_of_exponent_le hn1 (show (1:ℝ)≤1+2*v by linarith)
    simpa only [Real.rpow_one] using H'
  have hY : Y≤N := by
    have H' := Real.rpow_le_rpow_of_exponent_le hn1 (show 1+v≤1+2*v by linarith)
    have hy : Y=(n:ℝ)^(1+v) := by unfold Y;rw [Real.rpow_add hn0,Real.rpow_one,mul_comm]
    exact hy.trans_le H'
  have hN : 1≤N := hn1.trans hnN
  have hN₀ : 0≤N := zero_le_one.trans hN
  have hL : L≤W := (effective_proxy_mixed_retained_size hn).1
  have hRat : X/D=P*Z*Y := by unfold X; exact mul_div_cancel_right₀ _ hD.ne'
  have hPZ : 0≤P*Z*Y := by unfold P Z Y; positivity
  have hTrim : 12*L*X/D≤(12*c*(4*c+4)*Z)*z^6*N := by
    rw [mul_div_assoc,hRat]
    calc
      _ ≤ (12*W)*(P*Z*Y) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hL (by norm_num)) hPZ
      _ = (12*c*(4*c+4)*Z)*x^6*Y := by unfold W P c' c x; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hX6 (by unfold Z;positivity)) hY
        (by unfold Y;positivity) (by unfold Z;positivity)
  have hB : (4*H+12*L*X/D+5376*Y+9)≤C*z^6*N := by
    have hZ6' := mul_le_mul_of_nonneg_right hZ6 hN₀
    unfold H C
    change 4*(N+2*(n:ℝ))+12*L*X/D+5376*Y+9 ≤ _
    linear_combination hTrim + 5397 * hZ6' + 5376 * hY + 8 * hnN + 9 * hN
  have hR : C*z^6*N≤(n:ℝ)^(1+3*v) := by
    calc
      _ ≤ (n:ℝ)^v*N := mul_le_mul_of_nonneg_right hPow hN₀
      _ = _ := by unfold N;rw [←Real.rpow_add hn0]; congr 1; ring
  refine ⟨hB.trans hR,?_⟩
  have hT0 : 0≤L*X/D := by
    rw [mul_div_assoc,hRat]
    exact mul_nonneg (by unfold L; positivity) hPZ
  have hY0 : 0≤Y := by unfold Y; positivity
  have hH0 : 0≤H := by unfold H; positivity
  apply le_trans _ (hB.trans hR)
  simp only [mul_assoc, mul_div_assoc] at hT0 ⊢
  linear_combination 9*hT0 + 3840*hY0 + 3*hH0

#print axioms effective_proxy_signed_rank_coefficients
end
end JSP960.TrueFourCycle
