module

public import TrueFourCycleIndependentOffShortActualConcreteRetainedEndpoint
public import TrueFourCycleIndependentOffInverseGrid
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators
noncomputable section

/-- Real accepted step: upper bound the reciprocal weight by the
exact logarithmic mass decrement. No replacement by a smooth clock
or a second exposed prefix. -/
theorem off_short_actual_reciprocal_log_step (m : ℝ) (hm : 3< m) :
    3/m ≤ Real.log m-Real.log (m-3) := by
  have hm₀ : 0< m := by linarith
  have hn : 0< m-3 := by linarith
  have hLog := Real.log_le_sub_one_of_pos (div_pos hn hm₀)
  rw [Real.log_div hn.ne' hm₀.ne'] at hLog
  have hFrac : (m-3)/m-1= -(3/m) := by
    field_simp [hm₀.ne']
    ring
  rw [hFrac] at hLog
  linarith

theorem off_short_actual_harmonic_mass_grid (m : ℝ) (H : ℕ)
    (hH : 0< m-3*(H:ℝ)) :
    (∑ i∈range H,3/(m-3*(i:ℝ)))≤Real.log m-Real.log (m-3*(H:ℝ)) := by
  induction H with
  | zero => simp
  | succ H ih =>
    have hx : 3< m-3*(H:ℝ) := by push_cast at hH; linarith
    have hx₀ : 0< m-3*(H:ℝ) := by linarith
    have hel : m-3*((H+1:ℕ):ℝ)=m-3*(H:ℝ)-3 := by push_cast; ring
    rw [Finset.sum_range_succ,hel]
    have hStep := off_short_actual_reciprocal_log_step (m-3*(H:ℝ)) hx
    linarith only [ih hx₀,hStep]

end
end JSP960.TrueFourCycle
