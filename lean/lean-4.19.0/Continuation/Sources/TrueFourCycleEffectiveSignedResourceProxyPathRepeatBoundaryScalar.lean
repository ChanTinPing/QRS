module

public import TrueFourCycleEffectiveSignedResourceProxyPathBoundaryPhaseSum
public import TrueFourCycleEffectiveSignedResourceProxyPathRepeatBoundaryAmplitude
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory intervalIntegral
open scoped Interval
noncomputable section

theorem effective_proxy_repeat_boundary_amplitude_scalar
    (p : ℕ) {U V : ℝ} (hU : 0≤U) (hV : 0≤V) :
    2*Real.exp (-(U+V))*effectiveProxyRepeatBoundaryPhaseCost p U ≤ 2*U ∧
    2*Real.exp (-(U+V))*effectiveProxyRepeatBoundaryPhaseCost p V ≤ 2*V := by
  have HB (W : ℝ) (hW : 0≤W) :
      effectiveProxyRepeatBoundaryPhaseCost p W≤W*Real.exp W := by
    simpa [effectiveProxyRepeatBoundaryPhaseCost] using
      effective_proxy_positive_boundary_phase_sum {p} hW
  have h (W : ℝ) (hW : 0≤W) (hW' : W≤U+V) :
      2*Real.exp (-(U+V))*effectiveProxyRepeatBoundaryPhaseCost p W ≤ 2*W := by
    calc
      _ ≤ (2*Real.exp (-(U+V)))*(W*Real.exp W) :=
        mul_le_mul_of_nonneg_left (HB W hW) (by positivity)
      _ = (2*W)*Real.exp (W-(U+V)) := by
        rw [sub_eq_add_neg,Real.exp_add]
        ring
      _ ≤ 2*W := by
        have H : Real.exp (W-(U+V))≤1 := by
          rw [←Real.exp_zero]
          exact Real.exp_le_exp.mpr (sub_nonpos.mpr hW')
        exact mul_le_of_le_one_right (by positivity) H
  exact ⟨h U hU (le_add_of_nonneg_right hV),h V hV (le_add_of_nonneg_left hU)⟩

#print axioms effective_proxy_repeat_boundary_amplitude_scalar
end
end JSP960.TrueFourCycle
