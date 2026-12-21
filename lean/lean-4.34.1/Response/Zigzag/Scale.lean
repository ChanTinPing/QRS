module

public import Response.Zigzag.Phase
@[expose] public section
open Real Filter
open scoped Topology
noncomputable section
namespace Response.Zigzag
def scale (n : ℕ) := 2 * logTwo n
theorem base_pos : 0 < log 2 := log_pos (by norm_num)

theorem large_log : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem large_scale : Tendsto scale atTop atTop :=
  (large_log.atTop_div_const base_pos).const_mul_atTop (by norm_num : (0:ℝ) < 2)

theorem scale_id (n : ℕ) : scale n * log 2 / 2 = log n := by
  unfold scale logTwo
  have := base_pos
  field_simp

theorem alpha_id {n : ℕ} (hn : 1 < n) :
    alphaZero n = scale n - 2 / log 2 * log (scale n) + (2 / log 2 + 1) := by
  have hn' : 0 < log n := log_pos (by exact_mod_cast hn)
  have h := base_pos
  unfold alphaZero scale logTwo
  rw [log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : log n / log 2 ≠ 0),
    log_div (exp_pos _).ne' (by norm_num : (2:ℝ) ≠ 0),log_exp]
  field_simp
  ring

theorem log_ratio : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
  isLittleO_log_id_atTop.tendsto_div_nhds_zero

theorem alpha_ratio : Tendsto (fun n => alphaZero n / scale n) atTop (𝓝 1) := by
  have ha := (log_ratio.comp large_scale).const_mul (2/log 2)
  have hb := tendsto_const_nhds (x := (2/log 2 + 1)).div_atTop large_scale
  have hh := ((tendsto_const_nhds (x := (1:ℝ))).sub ha).add hb
  simp only [mul_zero,sub_zero,add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 1,large_scale.eventually (eventually_gt_atTop 0)]
    with n hn hn'
  simp only [Function.comp_apply,alpha_id hn]
  field_simp

theorem large_alpha : Tendsto alphaZero atTop atTop := by
  have h := alpha_ratio.pos_mul_atTop (by norm_num : (0:ℝ) < 1) large_scale
  apply h.congr'
  filter_upwards [large_scale.eventually (eventually_gt_atTop 0)] with n hn
  exact div_mul_cancel₀ _ hn.ne'

theorem cap_ratio : Tendsto (fun n => (cap n : ℝ) / scale n) atTop (𝓝 1) := by
  have h := (tendsto_nat_floor_div_atTop.comp large_alpha).mul alpha_ratio
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [large_alpha.eventually (eventually_gt_atTop 0)] with n hn
  exact div_mul_div_cancel₀ hn.ne'

theorem large_cap : Tendsto (fun n => (cap n:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp large_alpha)
end Response.Zigzag
