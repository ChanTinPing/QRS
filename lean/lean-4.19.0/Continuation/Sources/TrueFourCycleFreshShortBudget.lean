module

public import TrueFourCycleFreshShortColumn
@[expose] public section

namespace JSP960.TrueFourCycle
noncomputable section

/-- The crude tip incidence (h) can be retained for the absolute
frozen-host sum; a sharper grid budget must pay it separately. -/
theorem off_fresh_short_coarse_clock_factor {h : ℝ} (hh : 0 ≤ h) :
    (Real.sqrt (1 + 2*h))⁻¹ * h ≤ Real.sqrt h := by
  have hS : Real.sqrt h ≤ Real.sqrt (1 + 2*h) :=
    Real.sqrt_le_sqrt (by linarith)
  have hP : 0 < Real.sqrt (1 + 2*h) :=
    Real.sqrt_pos.2 (by linarith)
  rw [inv_mul_eq_div, div_le_iff₀ hP]
  conv_lhs => rw [← Real.sq_sqrt hh, pow_two]
  exact mul_le_mul_of_nonneg_left hS (Real.sqrt_nonneg h)

/-- One stopped grid cell in the units of the actual signed gradient.
The host-local field has budget n*h (not n), before signed transport. -/
theorem off_fresh_short_grid_scale {n h d P J z q : ℝ}
    (hn : 0<n) (hh : 0<h) (hd : 0<d)
    (hP : 0≤P) (hJ : 0≤J) (hz : 0≤z)
    (hq : q ≤ (Real.sqrt h)⁻¹) :
    (n*d)/(n*d*h) * (Real.sqrt n/Real.sqrt h) * (P*q*(n*h)*(J+1+h*z)) ≤
      P*(n*Real.sqrt n)*((J+1)/h+z) := by
  have hs : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  have hcoef : 0 ≤ (n*d)/(n*d*h) * (Real.sqrt n/Real.sqrt h) *
      (P*(n*h)*(J+1+h*z)) := by positivity
  calc
    _ = ((n*d)/(n*d*h) * (Real.sqrt n/Real.sqrt h) *
      (P*(n*h)*(J+1+h*z))) * q := by ring
    _ ≤ _ * (Real.sqrt h)⁻¹ := mul_le_mul_of_nonneg_left hq hcoef
    _ = _ := by
      field_simp [hn.ne',hh.ne',hd.ne',hs.ne']
      rw [mul_assoc (n*d*h) (Real.sqrt h) (Real.sqrt h), Real.mul_self_sqrt hh.le]
      ring

end
end JSP960.TrueFourCycle
