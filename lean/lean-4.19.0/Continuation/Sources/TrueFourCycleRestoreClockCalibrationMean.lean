module

public import TrueFourCycleRestoreWeightedProbePolynomial
public import TrueFourCycleRestoreNamedPair
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Filter JSP960.BookPrivateCavity JSP960.BookSingleSurvival.OffPathTiming
open scoped Classical
noncomputable section

theorem restore_clock_benchmark_integrable (D : ℝ) (hD : 0<D) :
    Integrable (benchmark D) clockMeasure := by
  have hC : ContinuousOn (benchmark D) (Icc (0:ℝ) 1) := by
    unfold benchmark
    apply ContinuousOn.inv₀
    · exact (Real.continuous_sqrt.comp (by fun_prop : Continuous (fun s : ℝ=>1+2*D*s))).continuousOn
    · intro s hs
      exact (Real.sqrt_pos.mpr (by nlinarith only [mul_nonneg hD.le hs.1])).ne'
  exact (hC.intervalIntegrable_of_Icc zero_le_one).1

theorem restore_clock_benchmark_mean (D : ℝ) (hD : 0<D) :
    (∫ t,benchmark D t ∂clockMeasure)≤2*(Real.sqrt D)⁻¹ := by
  have hB := benchmark_power_integral_budget hD (by norm_num : (0:ℝ)≤1)
    (show (0:ℝ)≤1 by norm_num) (show (1:ℝ)<2 by norm_num)
  have hI : (∫ s in (0:ℝ)..1,benchmark D s)≤2*(2*D)^(-1/2:ℝ) := by
    simp only [Real.rpow_one,Real.one_rpow,mul_one,show (1:ℝ)-1/2=1/2 by norm_num] at hB
    exact hB.trans_eq (by ring)
  have hS : (2*D)^(-1/2:ℝ)≤(Real.sqrt D)⁻¹ := by
    rw [show (-1/2:ℝ)=-(1/2) by ring,Real.rpow_neg (by positivity),←Real.sqrt_eq_rpow]
    exact inv_anti₀ (Real.sqrt_pos.mpr hD)
      (Real.sqrt_le_sqrt (show D≤2*D by linarith only [hD]))
  have hEq : (∫ t,benchmark D t ∂clockMeasure)=∫ t in (0:ℝ)..1,benchmark D t := by
    exact (intervalIntegral.integral_of_le zero_le_one).symm
  rw [hEq]
  exact hI.trans (mul_le_mul_of_nonneg_left hS (by norm_num))

/-- One or two active named clocks may be charged separately after
    signed independence. Marginalizing doesn't lose the chord integral
    and doesn't identify the marks with each other. -/
theorem restore_clock_relative_integrated_mean {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (u v H : X→ℝ) (D B C : ℝ)
    (hD : 0<D) (hB : 0≤B)
    (hU : MeasurePreserving u ν clockMeasure) (hV : MeasurePreserving v ν clockMeasure)
    (hI : Integrable H ν)
    (hCal : ∀ᵐ z ∂ν,|H z|≤B*(benchmark D (u z)+benchmark D (v z))+C) :
    |∫ z,H z ∂ν|≤4*B*(Real.sqrt D)⁻¹+C := by
  have hQI := restore_clock_benchmark_integrable D hD
  have hU' : Integrable (fun z=>benchmark D (u z)) ν := (hU.integrable_comp hQI.aestronglyMeasurable).mpr hQI
  have hV' : Integrable (fun z=>benchmark D (v z)) ν := (hV.integrable_comp hQI.aestronglyMeasurable).mpr hQI
  have hU0 : (∫ z,benchmark D (u z) ∂ν)=∫ t,benchmark D t ∂clockMeasure := by
    rw [←hU.map_eq]
    symm
    refine integral_map hU.measurable.aemeasurable ?_
    rw [hU.map_eq]
    exact hQI.aestronglyMeasurable
  have hV0 : (∫ z,benchmark D (v z) ∂ν)=∫ t,benchmark D t ∂clockMeasure := by
    rw [←hV.map_eq]
    symm
    refine integral_map hV.measurable.aemeasurable ?_
    rw [hV.map_eq]
    exact hQI.aestronglyMeasurable
  refine (abs_integral_le_integral_abs).trans ((integral_mono_ae hI.abs
    (((hU'.add hV').const_mul B).add (integrable_const C)) hCal).trans ?_)
  have hSum : (∫ z,B*(benchmark D (u z)+benchmark D (v z))+C ∂ν) =
      (∫ z,B*(benchmark D (u z)+benchmark D (v z)) ∂ν) + ∫ _ : X,C ∂ν :=
    integral_add ((hU'.add hV').const_mul B) (integrable_const C)
  have hPair : (∫ z,benchmark D (u z)+benchmark D (v z) ∂ν) =
      (∫ z,benchmark D (u z) ∂ν) + ∫ z,benchmark D (v z) ∂ν := integral_add hU' hV'
  change (∫ z,B*(benchmark D (u z)+benchmark D (v z))+C ∂ν) ≤ _
  rw [hSum,integral_const_mul,hPair,hU0,hV0,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  have hQ := restore_clock_benchmark_mean D hD
  exact (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add hQ hQ) hB) C).trans_eq (by ring)

end
end JSP960.TrueFourCycle
