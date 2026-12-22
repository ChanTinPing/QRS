module

public import TrueFourCycleEffectiveSpokeBudget
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set intervalIntegral JSP960.BookPrivateCavity
noncomputable section

/-- Uniform pointwise error in the triangular shared-chord integrand. -/
theorem restore_shifted_sqrt_integrand (s z : ℝ) (hs : 0≤s) (hz : 0<z) :
    0≤Real.sqrt s-s/Real.sqrt (s+z) ∧
    Real.sqrt s-s/Real.sqrt (s+z)≤Real.sqrt z := by
  have hP : 0<Real.sqrt (s+z) := Real.sqrt_pos.mpr (by linarith)
  have hZ : 0<Real.sqrt z := Real.sqrt_pos.mpr hz
  have hZZ := Real.sq_sqrt hz.le
  have hSS := Real.sq_sqrt hs
  have hOrder : Real.sqrt s≤Real.sqrt (s+z) := Real.sqrt_le_sqrt (by linarith)
  have hOrderZ : Real.sqrt z≤Real.sqrt (s+z) := Real.sqrt_le_sqrt (by linarith)
  have hProd := mul_le_mul_of_nonneg_left hOrder (Real.sqrt_nonneg s)
  have hProdZ := mul_le_mul_of_nonneg_left hOrderZ hZ.le
  constructor
  · apply sub_nonneg.mpr
    apply (div_le_iff₀ hP).mpr
    nlinarith only [hProd,hSS]
  · have hId : s/Real.sqrt (s+z)=Real.sqrt (s+z)-z/Real.sqrt (s+z) := by
      field_simp [hP.ne']
      rw [Real.sq_sqrt (add_nonneg hs hz.le),add_sub_cancel_right]
    have hZE : z/Real.sqrt (s+z)≤Real.sqrt z := (div_le_iff₀ hP).mpr
      (by nlinarith only [hProdZ,hZZ])
    rw [hId]
    linarith only [hOrder,hZE]

theorem restore_sqrt_unit_integral :
    (∫ s in (0:ℝ)..1, Real.sqrt s)=2/3 := by
  simp only [Real.sqrt_eq_rpow]
  rw [integral_rpow (Or.inl (show (-1:ℝ)<1/2 by norm_num))]
  norm_num [Real.zero_rpow]

theorem restore_chord_integral_error (z : ℝ) (hz : 0<z) :
    0≤(4/3:ℝ)-2*(∫ s in (0:ℝ)..1,s/Real.sqrt (s+z)) ∧
    (4/3:ℝ)-2*(∫ s in (0:ℝ)..1,s/Real.sqrt (s+z))≤2*Real.sqrt z := by
  have hC : ContinuousOn (fun s : ℝ=>s/Real.sqrt (s+z)) (Icc (0:ℝ) 1) :=
    continuous_id.continuousOn.div ((Real.continuous_sqrt.comp (by fun_prop :
      Continuous (fun s : ℝ=>s+z))).continuousOn)
      (fun s hs=>(Real.sqrt_pos.mpr (by nlinarith only [hs.1,hz])).ne')
  have hI : IntervalIntegrable (fun s : ℝ=>s/Real.sqrt (s+z)) volume 0 1 :=
    hC.intervalIntegrable_of_Icc (by norm_num : (0:ℝ)≤1)
  have hS : IntervalIntegrable Real.sqrt volume 0 1 := Real.continuous_sqrt.intervalIntegrable _ _
  have hF : IntervalIntegrable (fun s : ℝ=>Real.sqrt s-s/Real.sqrt (s+z)) volume 0 1 := hS.sub hI
  have hL : 0≤∫ s in (0:ℝ)..1,Real.sqrt s-s/Real.sqrt (s+z) := by
    apply intervalIntegral.integral_nonneg (μ:=volume) (by norm_num)
    intro s hs
    exact (restore_shifted_sqrt_integrand s z hs.1 hz).1
  have hU : (∫ s in (0:ℝ)..1,Real.sqrt s-s/Real.sqrt (s+z))≤Real.sqrt z := by
    have h := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1) hF
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ=>Real.sqrt z) volume 0 1)
      (fun s hs=>(restore_shifted_sqrt_integrand s z hs.1 hz).2)
    simpa only [intervalIntegral.integral_const,sub_zero,one_smul] using h
  rw [intervalIntegral.integral_sub hS hI,restore_sqrt_unit_integral] at hL hU
  exact ⟨by linarith only [hL],by linarith only [hU]⟩

theorem restore_benchmark_chord_rescale (D : ℝ) (hD : 0<D) :
    Real.sqrt (2*D)*(∫ s in (0:ℝ)..1,s*benchmark D s)=
      ∫ s in (0:ℝ)..1,s/Real.sqrt (s+(2*D)⁻¹) := by
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s hs
  have hs' : s ∈ Icc (0:ℝ) 1 := by simpa [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using hs
  have h2 : 0<2*D := by positivity
  have hEq : 1+2*D*s=(2*D)*(s+(2*D)⁻¹) := by field_simp [h2.ne']; ring
  have hA : Real.sqrt (2*D)≠0 := (Real.sqrt_pos.mpr h2).ne'
  have hB : Real.sqrt (s+(2*D)⁻¹)≠0 :=
    (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos hs'.1 (inv_pos.mpr h2))).ne'
  dsimp only [benchmark]
  rw [hEq,Real.sqrt_mul h2.le]
  field_simp [hA,hB]

theorem restore_shared_chord_coefficient (D : ℝ) (hD : 0<D) :
    0≤(4/3:ℝ)-Real.sqrt (2*D)*(2*(∫ s in (0:ℝ)..1,s*benchmark D s)) ∧
    (4/3:ℝ)-Real.sqrt (2*D)*(2*(∫ s in (0:ℝ)..1,s*benchmark D s))≤2*Real.sqrt ((2*D)⁻¹) := by
  rw [show Real.sqrt (2*D)*(2*(∫ s in (0:ℝ)..1,s*benchmark D s)) =
    2*(Real.sqrt (2*D)*(∫ s in (0:ℝ)..1,s*benchmark D s)) by ring,
    restore_benchmark_chord_rescale D hD]
  exact restore_chord_integral_error _ (by positivity)

#print axioms restore_shared_chord_coefficient
end
end JSP960.TrueFourCycle
