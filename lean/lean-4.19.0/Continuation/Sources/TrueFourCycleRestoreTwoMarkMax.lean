module

public import TrueFourCycleRawProxyTriangleFubini
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory JSP960.BookPrivateCavity intervalIntegral
noncomputable section

theorem restore_two_uniform_marks_not_tied :
    ∀ᵐ z : ℝ×ℝ ∂(clockMeasure.prod clockMeasure),z.1≠z.2 := by
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  rw [ae_iff]
  simp only [ne_eq,not_not]
  rw [Measure.prod_apply_symm (measurableSet_eq_fun measurable_fst measurable_snd)]
  have hZ (y : ℝ) : clockMeasure ((fun x : ℝ=>(x,y)) ⁻¹'
      {z : ℝ×ℝ | z.1=z.2})=0 := by
    change clockMeasure ({x : ℝ | x=y})=0
    rw [show {x : ℝ | x=y}={y} by ext x; simp]
    exact measure_singleton y
  simp_rw [hZ]
  exact lintegral_zero

set_option maxHeartbeats 900000 in
/-- The shared chord is tested at the maximum of its two independent marks.
    This identity uses the exact clock product, not a mean-field density trick. -/
theorem restore_two_mark_max (f : ℝ→ℝ) (hf : Continuous f) :
    (∫ z : ℝ×ℝ,f (max z.1 z.2) ∂(clockMeasure.prod clockMeasure)) =
      2*(∫ t in (0:ℝ)..1,t*f t) := by
  let μ := clockMeasure.prod clockMeasure
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let F (z : ℝ×ℝ) := f z.1
  let L := nativeSourceTimeTriangle.indicator F
  let U (z : ℝ×ℝ) := L (Prod.swap z)
  obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).bddAbove_image hf.norm.continuousOn
  have hI : Integrable L μ := (integrable_const (max 0 B)).mono'
    ((hf.measurable.comp measurable_fst).indicator native_source_time_triangle_measurable).aestronglyMeasurable (by
      filter_upwards [native_source_unit_square_both] with z hz
      by_cases h : z∈nativeSourceTimeTriangle
      · rw [show L z=f z.1 by exact Set.indicator_of_mem h _]
        exact (hB ⟨z.1,⟨hz.1.1.le,hz.1.2⟩,rfl⟩).trans (le_max_right _ _)
      · rw [show L z=0 by exact Set.indicator_of_notMem h _,norm_zero]
        exact le_max_left _ _)
  have hS : MeasurePreserving (Prod.swap : ℝ×ℝ→ℝ×ℝ) μ μ :=
    Measure.measurePreserving_swap
  have hEmb : MeasurableEmbedding (Prod.swap : ℝ×ℝ→ℝ×ℝ) :=
    (MeasurableEquiv.prodComm : (ℝ×ℝ) ≃ᵐ (ℝ×ℝ)).measurableEmbedding
  have hIU : Integrable U μ := (hS.integrable_comp_emb hEmb).mpr hI
  have hUS : (∫ z,U z ∂μ)=∫ z,L z ∂μ := hS.integral_comp hEmb L
  have hEq : ∀ᵐ z : ℝ×ℝ ∂μ, f (max z.1 z.2)=L z+U z := by
    filter_upwards [restore_two_uniform_marks_not_tied] with z hZ
    rcases lt_or_gt_of_ne hZ with hz|hz
    · rw [max_eq_right hz.le]
      have hL : z∉nativeSourceTimeTriangle := not_le_of_gt hz
      have hU : Prod.swap z∈nativeSourceTimeTriangle := hz.le
      have hUeq : U z = f z.2 := Set.indicator_of_mem hU F
      rw [hUeq,show L z=0 from Set.indicator_of_notMem hL F,zero_add]
    · rw [max_eq_left hz.le]
      have hL : z∈nativeSourceTimeTriangle := hz.le
      have hU : Prod.swap z∉nativeSourceTimeTriangle := not_le_of_gt hz
      simp only [L,U,F,Set.indicator_of_mem hL,Set.indicator_of_notMem hU,add_zero]
  rw [integral_congr_ae hEq,integral_add hI hIU,hUS,←two_mul]
  congr 1
  rw [show (∫ z,L z ∂μ) = (∫ z in nativeSourceTimeTriangle,F z ∂μ) by
    exact integral_indicator native_source_time_triangle_measurable]
  rw [raw_proxy_triangle_fubini F (hf.comp continuous_fst).continuousOn]
  rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have ht' : t∈Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
  rw [raw_proxy_moving_integral_eq F ht']
  change (∫ _s in (0:ℝ)..t,f t)=t*f t
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]

end
end JSP960.TrueFourCycle
