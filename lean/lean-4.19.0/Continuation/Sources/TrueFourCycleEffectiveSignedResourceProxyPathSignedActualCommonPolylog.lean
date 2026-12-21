module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedPhysicalCommonActual
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter
open scoped Topology
noncomputable section

/-- All explicitly retained common-law phase costs fit in a fixed power
of the logarithm. This scalar bound is independent from the actual host
and the private-law witness. -/
theorem effective_proxy_signed_actual_common_polylog
    (W d s : ℕ) {v : ℝ} (hv : 0≤v) {η : ℝ} (hη : 0<η) :
    ∀ᶠ n : ℕ in atTop,∀ U : ℝ,0≤U→U≤Real.log (n:ℝ) →
    let c := effectiveProxyNativeShortCoefficient
    let Z := 1+20*Real.log (n:ℝ)
    let X := 1+(s:ℝ)*10^s
    let Y := (n:ℝ)^(1+v)
    let A := (4*(W:ℝ)+10)*Z^W*Y
    let B := (32*X)*Y
    let C := (8*c+4)*c^2*(4*X)*Z^8*(n:ℝ)
    let H := 4*Y+8*((n:ℝ)*16*(1+(d:ℝ)*10^d)*(U^d/(d.factorial:ℝ))*U)
    H+c*Z^2*(A+B+C)≤(n:ℝ)^(1+v+η) := by
  let c := effectiveProxyNativeShortCoefficient
  let X := 1+(s:ℝ)*10^s
  let C₀ := 128*(1+(d:ℝ)*10^d)
  let C₁ := 4*(W:ℝ)+10
  let C₂ := 32*X
  let C₃ := (8*c+4)*c^2*(4*X)
  let C₄ := 4+C₀+c*(C₁+C₂+C₃)
  let j := max (d+1) (max (W+2) 10)
  have hc : 0≤c := effective_proxy_native_short_coefficient_nonneg
  have hC₄ : 0≤C₄ := by unfold C₄ C₀ C₁ C₂ C₃ X; positivity
  filter_upwards [eventually_ge_atTop (1:ℕ),
    effective_proxy_fixed_polylog_below_small_power C₄ j hη hC₄] with n hn hPoly
  intro U hU hUL c' Z X' Y A B C H
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := zero_lt_one.trans_le hn1
  have hLog := Real.log_nonneg hn1
  have hZ : 1≤Z := by unfold Z; linarith
  have hUZ : U≤Z := by unfold Z; linarith
  have hZ₀ : 0≤Z := zero_le_one.trans hZ
  have hY : 0≤Y := Real.rpow_nonneg hn0.le _
  have hnY : (n:ℝ)≤Y := by
    rw [show Y=(n:ℝ)*(n:ℝ)^v by unfold Y;rw [Real.rpow_add hn0,Real.rpow_one]]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.one_le_rpow hn1 hv) hn0.le
  have hJ (k : ℕ) (hk : k≤j) : Z^k≤Z^j := pow_le_pow_right₀ hZ hk
  have hJl : d+1≤j := le_max_left _ _
  have hJw : W+2≤j := (le_max_left _ _).trans (le_max_right _ _)
  have hJ10 : 10≤j := (le_max_right _ _).trans (le_max_right _ _)
  have hFac : (1:ℝ)≤d.factorial := by exact_mod_cast (Nat.succ_le_of_lt (Nat.factorial_pos d))
  have hUdiv : U^d/(d.factorial:ℝ)≤Z^d := by
    apply (div_le_iff₀ (zero_lt_one.trans_le hFac)).mpr
    exact (pow_le_pow_left₀ hU hUZ _).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hFac (pow_nonneg hZ₀ d))
  have hUprod : (U^d/(d.factorial:ℝ))*U≤Z^j :=
    (mul_le_mul hUdiv hUZ hU (pow_nonneg hZ₀ _)).trans
      (by rw [←pow_succ]; exact hJ _ hJl)
  have hH : H≤(4+C₀)*Y*Z^j := by
    have hH₁ : (4:ℝ)*Y≤4*Y*Z^j := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (one_le_pow₀ hZ : 1≤Z^j) (show 0≤4*Y by positivity)
    have hH₂ := mul_le_mul_of_nonneg_left (mul_le_mul hnY hUprod
      (show 0≤(U^d/(d.factorial:ℝ))*U by positivity) hY) (show 0≤C₀ by unfold C₀;positivity)
    unfold H C₀
    unfold C₀ at hH₂
    linarith only [hH₁,hH₂]
  have hA : Z^2*A≤C₁*Y*Z^j := by
    calc
      _ = C₁*Y*Z^(W+2) := by unfold A C₁;rw [pow_add];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hJ _ hJw) (by unfold C₁;positivity)
  have hB : Z^2*B≤C₂*Y*Z^j := by
    calc
      _ = C₂*Y*Z^2 := by unfold B C₂; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hJ _ (by omega)) (by unfold C₂ X;positivity)
  have hC : Z^2*C≤C₃*Y*Z^j := by
    calc
      _ = C₃*(n:ℝ)*Z^10 := by unfold C C₃;ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hnY (by unfold C₃ X;positivity))
        (hJ _ hJ10) (pow_nonneg hZ₀ _) (by unfold C₃ X;positivity)
  have hABC := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hA hB) hC) hc
  calc
    _ ≤ C₄*Y*Z^j := by unfold C₄; nlinarith only [hH,hABC]
    _ = Y*(C₄*Z^j) := by ring
    _ ≤ Y*(n:ℝ)^η := mul_le_mul_of_nonneg_left hPoly hY
    _ = _ := by unfold Y; rw [←Real.rpow_add hn0]

#print axioms effective_proxy_signed_actual_common_polylog
end
end JSP960.TrueFourCycle
