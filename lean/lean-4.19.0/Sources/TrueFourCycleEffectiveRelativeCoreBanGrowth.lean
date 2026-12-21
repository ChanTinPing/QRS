module

public import TrueFourCycleEffectiveRelativeCorePhysicalNumbers
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set Real Asymptotics
open scoped Topology

theorem effective_core_polylog_ban_admitted {v c : ℝ} (hv : 0<v) (hc : 0≤c) :
    ∀ᶠ n : ℕ in atTop, c*(1+Real.log (n:ℝ))^2 ≤ (n:ℝ)^v := by
  have hw : 0<v/4 := by positivity
  have h₁ := (isLittleO_log_rpow_atTop hw).bound (show (0:ℝ)<1 by norm_num)
  have h₂ := (tendsto_rpow_atTop (show 0<v/2 by positivity)).eventually_ge_atTop (4*c)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually h₁,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually h₂,
    eventually_ge_atTop (2:ℕ)] with n hlog hc' hn
  have hn₁ : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hn₀ : (0:ℝ)<n := zero_lt_one.trans_le hn₁
  have hP := Real.one_le_rpow hn₁ hw.le
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hn₁),
    abs_of_nonneg (Real.rpow_nonneg hn₀.le _),one_mul] at hlog
  have hS : 1+Real.log (n:ℝ)≤2*(n:ℝ)^(v/4) := by linarith
  have hC : ((n:ℝ)^(v/4))^2=(n:ℝ)^(v/2) := by
    rw [←Real.rpow_mul_natCast hn₀.le]
    congr 1
    norm_num
    ring
  have hD : ((n:ℝ)^(v/2))^2=(n:ℝ)^v := by
    rw [←Real.rpow_mul_natCast hn₀.le]
    congr 1
    norm_num
  calc
    _ ≤ c*(2*(n:ℝ)^(v/4))^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith [Real.log_nonneg hn₁]) hS 2) hc
    _ = (4*c)*((n:ℝ)^(v/2)) := by rw [mul_pow,hC]; ring
    _ ≤ _ := by rw [←hD,sq]; exact mul_le_mul_of_nonneg_right hc' (Real.rpow_nonneg hn₀.le _)

#print axioms effective_core_polylog_ban_admitted
end JSP960.TrueFourCycle
