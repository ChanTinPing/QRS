module

public import Response.Regular.PolylogRate
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

theorem derivative_coefficients (A : ℝ) (ha : 0 < A) :
    ∀ᶠ k : ℕ in atTop, 0 ≤ derivativeBase A k ∧
      derivativeBase A k * reciprocalRoot k ≤ 1/30 ∧
      0 ≤ derivativeCap A k ∧ derivativeCap A k ≤ 1/6 := by
  filter_upwards [polylog_rate (30*A) (show (0:ℝ) < 1/2 by norm_num) (show 0 < 6 by decide),
    eventually_ge_atTop (1:ℕ),
    (log_grows (show Tendsto (fun i : ℕ => i) atTop atTop from tendsto_id)).eventually
      (eventually_ge_atTop (1+6*A))] with k h hk l
  have p : 0 < (k:ℝ) := by exact_mod_cast hk
  have b : 1 ≤ log k := by linarith
  unfold derivativeBase reciprocalRoot derivativeCap
  refine ⟨by positivity,?_,by positivity,?_⟩
  · rw [exp_sqrt p,← mul_div_assoc,div_le_iff₀ (exp_pos _)]
    rw [show log k*(1/2) = log k/2 by ring] at h
    linarith only [h]
  · rw [div_le_iff₀ (by positivity)]
    linarith only [le_self_pow₀ b (by decide : 4 ≠ 0),l]

theorem uniform_unit_derivative (A : ℝ) (ha : 0 < A) :
    ∀ᶠ k : ℕ in atTop, ∀ x V W e : ℝ, V ≤ 3 → W ≤ 12 → e ≤ 3 →
      |x| ≤ derivativeBase A k * reciprocalRoot k * V +
        derivativeBase A k * (reciprocalRoot k)^2 * W + derivativeCap A k*e →
        |x| ≤ 1 := by
  filter_upwards [derivative_coefficients A ha,eventually_ge_atTop (1:ℕ)] with k c h
  intro x V W e v w u a
  obtain ⟨b,hb,n,l⟩ := c
  obtain ⟨p,q,_⟩ := root_scale (show 1 ≤ (k:ℝ) by exact_mod_cast h)
  have y := mul_le_of_le_one_right (mul_nonneg b p.le) q
  have r := mul_le_mul_of_nonneg_left v (mul_nonneg b p.le)
  have t := mul_le_mul_of_nonneg_left w (mul_nonneg b (sq_nonneg (reciprocalRoot k)))
  linarith only [a,y,hb,l,r,t,mul_le_mul_of_nonneg_left u n]

end Response.Regular
