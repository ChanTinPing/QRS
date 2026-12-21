module

public import TrueFourCycleRestoreHomogeneousMarkMean
public import TrueFourCycleRestoreClockCalibrationMean
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Filter JSP960.BookPrivateCavity JSP960.BookSingleSurvival.OffPathTiming
open scoped Classical
noncomputable section

/-- An absent gate's mark is not averaged as though its sentinel 0
    were an active chord cutoff. The inverse-square-root saving
    persists with one live gate as well as with two. -/
theorem restore_active_clock_relative_integrated {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (u v H : X→ℝ) (D B C : ℝ)
    (hD : 0<D) (hB : 0≤B) (onL onR : Bool)
    (hU : onL=true → MeasurePreserving u ν clockMeasure)
    (hV : onR=true → MeasurePreserving v ν clockMeasure)
    (hI : Integrable H ν)
    (hCal : ∀ᵐ z ∂ν, |H z|≤ B*((if onL then benchmark D (u z) else 0)+
      (if onR then benchmark D (v z) else 0))+C) :
    |∫ z,H z ∂ν|≤4*B*(Real.sqrt D)⁻¹+C := by
  let qL (z : X) := if onL then benchmark D (u z) else 0
  let qR (z : X) := if onR then benchmark D (v z) else 0
  let Q := 2*(Real.sqrt D)⁻¹
  have hQ : 0≤Q := by unfold Q; positivity
  have hAux (w : X→ℝ) (on : Bool) (hw : on=true → MeasurePreserving w ν clockMeasure) :
      Integrable (fun z=>if on then benchmark D (w z) else 0) ν ∧
      (∫ z,(if on then benchmark D (w z) else 0) ∂ν)≤Q := by
    cases h : on
    · simpa only [h,Bool.false_eq_true,if_false,integral_zero] using
        (show Integrable (fun _ : X=>(0:ℝ)) ν ∧ 0≤Q from ⟨integrable_zero _ _ _,hQ⟩)
    · have hw' := hw h
      have hI' := restore_clock_benchmark_integrable D hD
      simp only [h,if_true]
      refine ⟨(hw'.integrable_comp hI'.aestronglyMeasurable).mpr hI',?_⟩
      have hP : (∫ z,benchmark D (w z) ∂ν)=∫ t,benchmark D t ∂clockMeasure := by
        rw [←hw'.map_eq]
        exact (integral_map hw'.measurable.aemeasurable (hw'.map_eq.symm ▸ hI'.aestronglyMeasurable)).symm
      rw [hP]
      exact restore_clock_benchmark_mean D hD
  have hL := hAux u onL hU
  have hR := hAux v onR hV
  refine (abs_integral_le_integral_abs).trans ((integral_mono_ae hI.abs
    (((hL.1.add hR.1).const_mul B).add (integrable_const C)) hCal).trans ?_)
  change (∫ z,B*(qL z+qR z)+C ∂ν)≤_
  have hLR : Integrable (fun z => qL z + qR z) ν := hL.1.add hR.1
  have hAdd : (∫ z, B * (qL z + qR z) + C ∂ν) =
      (∫ z, B * (qL z + qR z) ∂ν) + ∫ _ : X, C ∂ν :=
    integral_add (hLR.const_mul B) (integrable_const C)
  have hPair : (∫ z, qL z + qR z ∂ν) =
      (∫ z, qL z ∂ν) + ∫ z, qR z ∂ν := integral_add hL.1 hR.1
  rw [hAdd, integral_const_mul, hPair, integral_const, Measure.real, measure_univ,
    ENNReal.toReal_one, one_smul]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add hL.2 hR.2) hB) _).trans_eq (by unfold Q; ring)

end
end JSP960.TrueFourCycle
