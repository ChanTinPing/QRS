module

public import CriticalQueryTrueResidualForestActualOriginalDensitySmall
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Filter
open scoped Topology
noncomputable section

theorem native_sqrt_polynomial_exp_tail (k a b : ℝ) (ha : 0<a) (hb : 0<b) :
    Tendsto (fun n : ℕ=>(√(n:ℝ))^k*Real.exp (-a*(√(n:ℝ))^b)) atTop (𝓝 0) := by
  have hX : Tendsto (fun n : ℕ=>(√(n:ℝ))^b) atTop atTop := by
    simp_rw [native_sqrt_power_to_population]
    exact (tendsto_rpow_atTop (show 0<b/2 by positivity)).comp tendsto_natCast_atTop_atTop
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k/b) a ha).comp hX
  convert h using 1
  funext n
  change (√(n:ℝ))^k*Real.exp (-a*(√(n:ℝ))^b)=((√(n:ℝ))^b)^(k/b)*Real.exp (-a*(√(n:ℝ))^b)
  rw [←Real.rpow_mul (Real.sqrt_nonneg _),show b*(k/b)=k by field_simp]

theorem native_original_row_tail_weighted (a : ℝ) (ha : 0<a) (k : ℝ) :
    Tendsto (fun n : ℕ=>(√(n:ℝ))^k*nativeOriginalRowTail a n) atTop (𝓝 0) := by
  have h1 := native_sqrt_polynomial_exp_tail k (a^2/256) (99/100) (by positivity) (by norm_num)
  have h2 := native_sqrt_polynomial_exp_tail (k+2) (a^2/256) (99/100) (by positivity) (by norm_num)
  have h := (h1.const_mul 2).add (h2.const_mul 2)
  have h' : ∀ᶠ n : ℕ in atTop, 0<(n:ℝ) := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact Nat.cast_pos.mpr (by omega)
  simp only [mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards [h'] with n hn
  unfold nativeOriginalRowTail
  dsimp only
  rw [Real.rpow_add (Real.sqrt_pos.mpr hn),Real.rpow_two]
  ring

#print axioms native_original_row_tail_weighted
end
end JSP960.CriticalQuery.FixedSample
