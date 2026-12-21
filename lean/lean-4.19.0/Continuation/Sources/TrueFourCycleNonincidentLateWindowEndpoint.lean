module

public import TrueFourCycleIndependentDebtAnnealed
public import TrueFourCycleNonincidentRimScale
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter
open scoped Topology
noncomputable section

/-- Convert the explicit summed nonincident risk into o_P(n^(3/2)).
The exceptional raw and overflow masses already include the full
coordinate count and the ordered-rim union. The separate dirty term
pays the genuinely clipped all-off root. -/
theorem nonincident_late_window_small
    (P Gate E : ℕ→ℝ) (A B : ℝ)
    (hP : ∀ᶠ n in atTop,0≤P n)
    (hGate : Tendsto Gate atTop (𝓝 0))
    (hClip : Tendsto E atTop (𝓝 0))
    (hPaid : ∀ᶠ n in atTop,
      P n ≤ Gate n+E n+A*(n:ℝ)^(-2/25:ℝ)+B*(n:ℝ)^(-12:ℝ)) :
    Tendsto P atTop (𝓝 0) := by
  have hCast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hPow := ((tendsto_rpow_neg_atTop (show (0:ℝ)<2/25 by norm_num)).comp hCast).const_mul A
  have hOver := ((tendsto_rpow_neg_atTop (show (0:ℝ)<12 by norm_num)).comp hCast).const_mul B
  have hPow' : Tendsto (fun n : ℕ =>A*(n:ℝ)^(-2/25:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,show -(2/25:ℝ)=-2/25 by ring] using hPow
  have hOver' : Tendsto (fun n : ℕ =>B*(n:ℝ)^(-12:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using hOver
  have hSum : Tendsto (fun n =>Gate n+E n+A*(n:ℝ)^(-2/25:ℝ)+B*(n:ℝ)^(-12:ℝ))
      atTop (𝓝 0) := by
    simpa using (((hGate.add hClip).add hPow').add hOver')
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum hP hPaid

end
end JSP960.TrueFourCycle
