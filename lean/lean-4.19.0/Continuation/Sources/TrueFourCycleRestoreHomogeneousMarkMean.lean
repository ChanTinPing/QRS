module

public import TrueFourCycleRestorePackedInnerCalibrated
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory Filter JSP960.BookPrivateCavity JSP960.BookSingleSurvival.OffPathTiming
open scoped BigOperators Classical
noncomputable section

theorem restore_clock_benchmark_square_integrable (D : ℝ) (hD : 0<D) :
    Integrable (fun t=>benchmark D t ^ 2) clockMeasure := by
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  have hI := restore_clock_benchmark_integrable D hD
  refine (integrable_const (1:ℝ)).mono' (hI.aestronglyMeasurable.pow 2) ?_
  filter_upwards [show ∀ᵐ t : ℝ ∂clockMeasure,t∈Ioc (0:ℝ) 1 from by
    unfold clockMeasure
    exact ae_restrict_mem measurableSet_Ioc] with t h
  obtain ⟨h₀,h₁⟩ := restore_benchmark_unit_bounded D t hD h.1.le
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  nlinarith only [mul_le_mul h₁ h₁ h₀.le (by norm_num)]

theorem restore_homogeneous_single_mark_integrable (D c : ℝ) (hD : 0<D) :
    Integrable (fun t=>-(benchmark D 1)^2*benchmark D t+
      2*c*benchmark D 1*(benchmark D t)^2) clockMeasure :=
  ((restore_clock_benchmark_integrable D hD).const_mul _).add
    ((restore_clock_benchmark_square_integrable D hD).const_mul _)

theorem restore_homogeneous_single_mark_mean (D c : ℝ) (hD : 0<D) :
    (∫ t,-(benchmark D 1)^2*benchmark D t+
      2*c*benchmark D 1*(benchmark D t)^2 ∂clockMeasure) =
       restoreHomogeneousSingleGate D c := by
  rw [integral_add ((restore_clock_benchmark_integrable D hD).const_mul _)
    ((restore_clock_benchmark_square_integrable D hD).const_mul _),
    integral_const_mul,integral_const_mul]
  unfold restoreHomogeneousSingleGate
  rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
  rfl

theorem restore_homogeneous_chord_mark_integral (D : ℝ) (hD : 0<D) :
    let μ := clockMeasure.prod clockMeasure
    Integrable (fun ts : ℝ×ℝ=>benchmark D (max ts.1 ts.2)) μ ∧
      (∫ ts : ℝ×ℝ,benchmark D (max ts.1 ts.2) ∂μ)=
        2*(∫ s in (0:ℝ)..1,s*benchmark D s) := by
  intro μ
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  have hC : ContinuousOn (benchmark D) (Icc (0:ℝ) 1) := by
    unfold benchmark
    apply ContinuousOn.inv₀
    · exact (Real.continuous_sqrt.comp (by fun_prop : Continuous (fun s : ℝ=>1+2*D*s))).continuousOn
    · intro s hs
      exact (Real.sqrt_pos.mpr (by nlinarith only [mul_nonneg hD.le hs.1])).ne'
  let f := benchmark D ∘ rawProxyUnitClip
  have hf : Continuous f := hC.comp_continuous raw_proxy_unit_clip_continuous raw_proxy_unit_clip_mem
  have hfB (t : ℝ) : |f t|≤1 := by
    obtain ⟨hh,hh'⟩ := restore_benchmark_unit_bounded D (rawProxyUnitClip t) hD (raw_proxy_unit_clip_mem t).1
    exact (abs_of_pos hh).trans_le hh'
  have hZ : ∀ᵐ ts : ℝ×ℝ ∂μ, f (max ts.1 ts.2)=benchmark D (max ts.1 ts.2) := by
    filter_upwards [native_source_unit_square_both] with ts hts
    have hM : max ts.1 ts.2∈Icc (0:ℝ) 1 :=
      ⟨hts.1.1.le.trans (le_max_left _ _),max_le hts.1.2 hts.2.2⟩
    simp [f,raw_proxy_unit_clip_eq hM]
  have hI : Integrable (fun ts : ℝ×ℝ=>f (max ts.1 ts.2)) μ := by
    refine (integrable_const (1:ℝ)).mono'
      ((hf.measurable.comp (measurable_fst.max measurable_snd)).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun ts=>by simpa only [Real.norm_eq_abs] using hfB (max ts.1 ts.2)
  refine ⟨hI.congr hZ,?_⟩
  rw [←integral_congr_ae hZ,restore_two_mark_max f hf,
    intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  simp [f,raw_proxy_unit_clip_eq (Ioc_subset_Icc_self hs)]

/-- Actual present marks are evaluated under uniform clock measure;
    the joint part uses their genuine product. The assumptions are
    only on the marked law, not conditioned on successful replay. -/
theorem restore_homogeneous_mark_score_mean {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (u v : X→ℝ)
    (l : Finset (Fin 4)) (D c : ℝ) (hD : 0<D) (onL onR : Bool)
    (hU : onL=true → MeasurePreserving u ν clockMeasure)
    (hV : onR=true → MeasurePreserving v ν clockMeasure)
    (hP : onL && onR → MeasurePreserving (fun x=>(u x,v x)) ν (clockMeasure.prod clockMeasure)) :
    let f (i : Fin 4) := (if i∈l then benchmark D 1 else 0)-c
    let C := restoreHomogeneousSingleGate D c
    (∫ x,restoreHomogeneousMarkScore l D c (u x) (v x) onL onR ∂ν)=
      (if onL then C*(f 2*f 3) else 0)+(if onR then C*(f 0*f 1) else 0)+
        (if onL && onR then restoreHomogeneousDiamondAmplitude D else 0) := by
  intro f C
  let h (t : ℝ) := -(benchmark D 1)^2*benchmark D t+2*c*benchmark D 1*(benchmark D t)^2
  let L (x : X) := if onL then h (u x)*(f 2*f 3) else 0
  let R (x : X) := if onR then h (v x)*(f 0*f 1) else 0
  let P (x : X) := if onL && onR then (benchmark D 1)^4*benchmark D (max (u x) (v x)) else 0
  have hI := restore_homogeneous_single_mark_integrable D c hD
  have hJ := restore_homogeneous_chord_mark_integral D hD
  have hL : Integrable L ν ∧ (∫ x,L x ∂ν)=(if onL then C*(f 2*f 3) else 0) := by
    cases hU' : onL
    · simp [L,hU']
    · have hh := hU hU'
      simp only [hU',ite_true,L]
      refine ⟨((hh.integrable_comp hI.aestronglyMeasurable).mpr hI).mul_const _,?_⟩
      rw [integral_mul_const]
      have hh' : (∫ x,h (u x) ∂ν)=∫ t,h t ∂clockMeasure := by
        rw [←hh.map_eq]
        exact (integral_map hh.measurable.aemeasurable (hh.map_eq.symm ▸ hI.aestronglyMeasurable)).symm
      rw [hh',restore_homogeneous_single_mark_mean D c hD]
  have hR : Integrable R ν ∧ (∫ x,R x ∂ν)=(if onR then C*(f 0*f 1) else 0) := by
    cases hV' : onR
    · simp [R,hV']
    · have hh := hV hV'
      simp only [hV',ite_true,R]
      refine ⟨((hh.integrable_comp hI.aestronglyMeasurable).mpr hI).mul_const _,?_⟩
      rw [integral_mul_const]
      have hh' : (∫ x,h (v x) ∂ν)=∫ t,h t ∂clockMeasure := by
        rw [←hh.map_eq]
        exact (integral_map hh.measurable.aemeasurable (hh.map_eq.symm ▸ hI.aestronglyMeasurable)).symm
      rw [hh',restore_homogeneous_single_mark_mean D c hD]
  have hP' : Integrable P ν ∧ (∫ x,P x ∂ν)=(if onL && onR then restoreHomogeneousDiamondAmplitude D else 0) := by
    by_cases hB : onL && onR
    · have hh := hP hB
      simp only [P,hB,ite_true]
      refine ⟨((hh.integrable_comp hJ.1.aestronglyMeasurable).mpr hJ.1).const_mul _,?_⟩
      rw [integral_const_mul]
      have hh' : (∫ x,benchmark D (max (u x) (v x)) ∂ν)=
          ∫ ts : ℝ×ℝ,benchmark D (max ts.1 ts.2) ∂(clockMeasure.prod clockMeasure) := by
        rw [←hh.map_eq]
        exact (integral_map hh.measurable.aemeasurable (hh.map_eq.symm ▸ hJ.1.aestronglyMeasurable)).symm
      rw [hh',hJ.2]
      rfl
    · simp [P,hB]
  change (∫ x,L x+R x+P x ∂ν)=_
  have hLR : Integrable (fun x => L x + R x) ν := hL.1.add hR.1
  have hAdd : (∫ x, (L x + R x) + P x ∂ν) =
      (∫ x, L x + R x ∂ν) + ∫ x, P x ∂ν := integral_add hLR hP'.1
  have hPair : (∫ x, L x + R x ∂ν) =
      (∫ x, L x ∂ν) + ∫ x, R x ∂ν := integral_add hL.1 hR.1
  rw [hAdd, hPair, hL.2, hR.2, hP'.2]

end
end JSP960.TrueFourCycle
