module

public import TrueFourCycleRestoreCommonCalibrationGuard
public import TrueFourCycleRestoreClockCalibrationMean
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookPrivateCavity.SameM
open scoped Topology Classical
noncomputable section

theorem eventually_restore_pad_near_cut :
    ∀ᶠ n : ℕ in atTop,0≤higherOffNativePad n ∧ higherOffNativePad n≤2*t4CutP n := by
  have hPad := eventually_shared_c4_padded_corridor (fun n=>(n:ℝ)^(-nativeC4CutA))
    (show 0<nativeC4CutA/4 by have h := native_c4_cut_a_pos; positivity)
    (canonical_row_delta_eventual native_c4_cut_a_pos)
  filter_upwards [hPad,native_terminal_integer_bounds,eventually_higher_off_native_pad,
    eventually_ge_atTop (12:ℕ)] with n hPad hI hP hn
  obtain ⟨_,_,_,_,_,_,_,hW,_,_⟩ := hI
  obtain ⟨_,_,hC⟩ := hPad _ hW
  have hP0 := (restore_cut_fraction_bounds n hn).2.1
  have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have h : (n:ℝ)*(higherOffNativePad n)^2≤(11/10:ℝ)*((n:ℝ)*(t4CutP n)^2) := hC
  have hSq : (higherOffNativePad n)^2≤(2*t4CutP n)^2 := by
    apply (mul_le_mul_iff_right₀ hN).mp
    refine h.trans ?_
    nlinarith only [mul_nonneg hN.le (sq_nonneg (t4CutP n))]
  exact ⟨hP.1,(sq_le_sq₀ hP.1 (by positivity)).mp hSq⟩

theorem eventually_restore_calibration_epsilon_small :
    ∀ᶠ n : ℕ in atTop,(3:ℝ)*(n:ℝ)^(-nativeC4CutA/4)∈Icc (0:ℝ) (1/10) := by
  have ha : 0<nativeC4CutA/4 := by have ha := native_c4_cut_a_pos; positivity
  have ht : Tendsto (fun n : ℕ=>(3:ℝ)*(n:ℝ)^(-(nativeC4CutA/4))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      ((tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop).const_mul (3:ℝ)
  filter_upwards [ht.eventually_le_const (by norm_num : (0:ℝ)<1/10)] with n h
  exact ⟨by positivity,by simpa only [neg_div] using h⟩

end
end JSP960.TrueFourCycle
