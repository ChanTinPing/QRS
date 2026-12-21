module

public import Response.Zigzag.Scale
@[expose] public section
open Real Filter
open scoped Topology
noncomputable section
namespace Response.Zigzag

theorem cap_by_log : Tendsto (fun n : ℕ => (cap n:ℝ)/log n) atTop (𝓝 (2/log 2)) := by
  have h := cap_ratio.mul_const (2/log 2)
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [large_log.eventually (eventually_gt_atTop 0)] with n hn
  unfold scale logTwo
  have := base_pos
  field_simp

theorem cap_by_n : Tendsto (fun n : ℕ => (cap n:ℝ)/n) atTop (𝓝 0) := by
  have h := cap_by_log.mul (log_ratio.comp tendsto_natCast_atTop_atTop)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [large_log.eventually (eventually_gt_atTop 0)] with n hn
  exact div_mul_div_cancel₀ hn.ne'

theorem cap_lt : ∀ᶠ n in atTop, cap n < n := by
  filter_upwards [cap_by_n.eventually (gt_mem_nhds (zero_lt_one' ℝ)),
    eventually_gt_atTop 0] with n hn hn'
  have ht := (div_lt_one (by positivity : 0 < (n:ℝ))).mp hn
  exact_mod_cast ht

theorem cap_err : Tendsto (fun n : ℕ => (1+log (cap n))/log n) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).div_atTop large_log
  have ha := h.add ((log_ratio.comp large_cap).mul cap_by_log)
  rw [zero_mul,add_zero] at ha
  apply ha.congr'
  filter_upwards [large_cap.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Function.comp_apply,div_mul_div_cancel₀ hn.ne',add_div]

theorem phase_bound (n : ℕ) : |phase n| ≤ 1 := by
  rw [phase,abs_of_nonneg (Int.fract_nonneg _)]
  exact (Int.fract_lt_one _).le

theorem phase_err : Tendsto (fun n => ((cap n:ℝ)/scale n - 1)*phase n) atTop (𝓝 0) := by
  have h := (cap_ratio.sub_const 1).abs
  rw [sub_self,abs_zero] at h
  apply squeeze_zero_norm _ h
  intro n
  simp only [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (phase_bound n)
end Response.Zigzag
