module

public import TrueFourCycleEffectiveSignedResourceProxyPathMixedScale
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter
open scoped Classical Topology
noncomputable section

/-- Absorb the explicit mixed-source phase polynomial with only one
additional small power. Fixed mixing order S and the exact cutoff
constant remain independent of n. -/
theorem effective_proxy_mixed_rank_coefficients {v : ℝ} (hv : 0<v)
    (S : ℕ) {c : ℝ} (hc : 0≤c) :
    ∀ᶠ n : ℕ in atTop,
      let W := c*(1+Real.log (n:ℝ))^2
      let P := (4*c+4)*(1+Real.log (n:ℝ))^4
      let Z := 4*(1+(S:ℝ)*10^S)
      ((32*W*P*Z+5376)*(n:ℝ)^v*n+3≤(n:ℝ)^(1+2*v)) ∧
      ((8*W*P*Z+1536)*(n:ℝ)^v*n+3≤(n:ℝ)^(1+2*v)) := by
  let Z := 4*(1+(S:ℝ)*10^S)
  let C := 32*c*(4*c+4)*Z+5379
  have hZ : 0≤Z := by unfold Z; positivity
  have hC : 0≤C := by unfold C; positivity
  filter_upwards [effective_proxy_fixed_polylog_below_small_power C 6 hv hC,
    eventually_ge_atTop (1:ℕ)] with n hPow hn
  intro W P Z₀
  have hn₁ : (1:ℝ)≤n := by exact_mod_cast hn
  have hn₀ : (0:ℝ)<n := zero_lt_one.trans_le hn₁
  have hnV : (1:ℝ)≤(n:ℝ)^v := Real.one_le_rpow hn₁ hv.le
  have hnV' : 1≤(n:ℝ)^v*n := by
    simpa only [one_mul] using mul_le_mul hnV hn₁ zero_le_one
      (show 0≤(n:ℝ)^v by positivity)
  let x := 1+Real.log (n:ℝ)
  let y := 1+20*Real.log (n:ℝ)
  have hLog := Real.log_nonneg hn₁
  have hxy : x≤y := by unfold x y;linarith
  have hx : 1≤x := by unfold x;linarith
  have hx₆ := one_le_pow₀ (n:=6) hx
  have hB : 32*W*P*Z₀+5379≤C*x^6 := by
    have h := mul_le_mul_of_nonneg_left hx₆ (show (0:ℝ)≤5379 by norm_num)
    unfold C W P
    change 32*(c*x^2)*((4*c+4)*x^4)*Z+5379≤(32*c*(4*c+4)*Z+5379)*x^6
    nlinarith only [h]
  have hMain : 32*W*P*Z₀+5379≤(n:ℝ)^v := by
    refine hB.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (zero_le_one.trans hx) hxy 6) hC).trans hPow)
  have hA : (32*W*P*Z₀+5376)*(n:ℝ)^v*n+3≤(n:ℝ)^(1+2*v) := by
    have h := mul_le_mul_of_nonneg_right hMain (show 0≤(n:ℝ)^v*n by positivity)
    have hThree : 3≤3*((n:ℝ)^v*n) := by linarith only [hnV']
    have hRate : (n:ℝ)^v*((n:ℝ)^v*n)=(n:ℝ)^(1+2*v) := by
      calc
        _ = ((n:ℝ)^v*(n:ℝ)^v)*(n:ℝ)^(1:ℝ) := by rw [Real.rpow_one];ring
        _ = (n:ℝ)^(v+v+1) := by rw [←Real.rpow_add hn₀,←Real.rpow_add hn₀]
        _ = _ := by congr 1;ring
    rw [←hRate]
    nlinarith only [h,hThree]
  refine ⟨hA,le_trans ?_ hA⟩
  have hWP : 0≤W*P*Z₀ := by unfold W P Z₀;positivity
  have h := mul_le_mul_of_nonneg_right
    (show 8*W*P*Z₀+1536≤32*W*P*Z₀+5376 by nlinarith only [hWP])
    (show 0≤(n:ℝ)^v*n by positivity)
  nlinarith only [h]

#print axioms effective_proxy_mixed_rank_coefficients
end
end JSP960.TrueFourCycle
