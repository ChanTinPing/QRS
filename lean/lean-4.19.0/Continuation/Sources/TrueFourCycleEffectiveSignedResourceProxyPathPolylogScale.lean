module

public import TrueFourCycleEffectiveSignedPolylogPower
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter
open scoped Topology
noncomputable section

theorem effective_proxy_fixed_polylog_below_small_power (C : ℝ) (m : ℕ)
    {η : ℝ} (hη : 0<η) (hC : 0≤C) :
    ∀ᶠ N : ℕ in atTop,C*(1+20*Real.log (N:ℝ))^m≤(N:ℝ)^η := by
  let k := max 1 m
  have hη₂ : 0<η/2 := by positivity
  have hCast := (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ=>(N:ℝ)) atTop atTop)
  have hConst := ((tendsto_rpow_atTop hη₂).comp hCast).eventually_ge_atTop C
  filter_upwards [effective_signed_polylog_below_power k hη₂,hConst,
    eventually_ge_atTop (1:ℕ)] with N hK hCN hN
  have hN1 : (1:ℝ)≤N := by exact_mod_cast hN
  have hN0 : 0<(N:ℝ) := zero_lt_one.trans_le hN1
  have hLog := Real.log_nonneg hN1
  let Z := 1+20*Real.log (N:ℝ)
  have hZ : 1≤Z := by unfold Z; linarith
  have hk : (1:ℝ)≤k := by exact_mod_cast (le_max_left 1 m)
  have hP : Z^m≤(N:ℝ)^(η/2) := by
    refine (pow_le_pow_right₀ hZ (le_max_right 1 m)).trans ?_
    change 2*(k:ℝ)*Z^k+2≤(N:ℝ)^(η/2) at hK
    exact (show Z^k≤2*(k:ℝ)*Z^k+2 by nlinarith [pow_nonneg (zero_le_one.trans hZ) k]).trans hK
  calc
    _ ≤ C*(N:ℝ)^(η/2) := mul_le_mul_of_nonneg_left hP hC
    _ ≤ (N:ℝ)^(η/2)*(N:ℝ)^(η/2) :=
      mul_le_mul_of_nonneg_right hCN (Real.rpow_nonneg hN0.le _)
    _ = _ := by rw [←Real.rpow_add hN0]; congr 1; ring

#print axioms effective_proxy_fixed_polylog_below_small_power
end
end JSP960.TrueFourCycle
