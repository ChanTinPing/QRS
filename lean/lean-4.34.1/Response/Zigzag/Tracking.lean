module

public import Response.Zigzag.Bulk
public import Response.Zigzag.Ratio
public import Response.Zigzag.Global
@[expose] public section
open Real Filter
open scoped Topology
noncomputable section
namespace Response.Zigzag

theorem tracking : Tracking := by
  have hu : Tendsto (fun n => bulk n / log n - phase n) atTop (𝓝 0) := by
    have h := phase_err.sub (cap_by_log.mul (cap_ratio.log (by norm_num)))
    rw [log_one,mul_zero,sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 1,large_alpha.eventually (eventually_ge_atTop 0),
      large_cap.eventually (eventually_ge_atTop 1),large_scale.eventually (eventually_gt_atTop 0)]
      with n hn ha hj hs
    exact (bulk_id hn (by exact_mod_cast hj) ha hs).symm
  have he : Tendsto (fun n => theta n - bulk n / log n) atTop (𝓝 0) := by
    have h := (cap_by_log.mul (((tendsto_const_nhds (x := (1:ℝ))).sub cap_by_n).log
      (by norm_num))).sub cap_err
    simp only [sub_zero,log_one,mul_zero] at h
    have hi := (eventually_gt_atTop 1).and (cap_lt.and (large_cap.eventually
      (eventually_ge_atTop 1)))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    · filter_upwards [hi] with n hn
      exact (bulk_error hn.1 (by exact_mod_cast hn.2.2) hn.2.1).1
    filter_upwards [hi] with n hn
    exact (bulk_error hn.1 (by exact_mod_cast hn.2.2) hn.2.1).2
  simpa only [Tracking,sub_add_sub_cancel,zero_add] using he.add hu

theorem of_phases (h : Phases) : Conjecture10 := full_sequence tracking h
end Response.Zigzag
