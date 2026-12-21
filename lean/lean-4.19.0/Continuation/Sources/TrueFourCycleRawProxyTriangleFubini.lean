module

-- Unverified source: literal triangle-measure to iterated history interface.
public import TrueFourCycleRawProxyMovingIntegral
public import TrueFourCycleNativeRawUnweightedSource
@[expose] public section

/-! The source estimate is recorded on the unit-square clock law
restricted to s≤t. Its use in the scalar comparison is the exact
iterated integral over s∈[0,t], including limits at both endpoints. -/
namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity
open MeasureTheory intervalIntegral Set Filter
open scoped Interval Topology
noncomputable section

theorem raw_proxy_triangle_fubini (F : ℝ×ℝ→ℝ)
    (hF : ContinuousOn F ((Icc (0:ℝ) 1) ×ˢ (Icc (0:ℝ) 1))) :
    (∫ z in nativeSourceTimeTriangle,F z ∂clockMeasure.prod clockMeasure) =
      ∫ t in (0:ℝ)..1,rawProxyMovingIntegral F t := by
  let μ : Measure (ℝ×ℝ) := clockMeasure.prod clockMeasure
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let K := (Icc (0:ℝ) 1) ×ˢ (Icc (0:ℝ) 1)
  let F₀ (z : ℝ×ℝ) : ℝ := F (rawProxyUnitClip z.1,rawProxyUnitClip z.2)
  let G := nativeSourceTimeTriangle.indicator F₀
  have hClip (z : ℝ×ℝ) (hz : z∈K) : F₀ z=F z := by
    unfold F₀
    rw [raw_proxy_unit_clip_eq hz.1,raw_proxy_unit_clip_eq hz.2]
  have hF₀ : Continuous F₀ := by
    have hC := raw_proxy_unit_clip_continuous
    exact hF.comp_continuous ((hC.comp continuous_fst).prodMk (hC.comp continuous_snd))
      (fun z=>⟨raw_proxy_unit_clip_mem z.1,raw_proxy_unit_clip_mem z.2⟩)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B,hB⟩ := hK.bddAbove_image hF.norm
  have hF₀b (z : ℝ×ℝ) : ‖F₀ z‖ ≤ max 0 B :=
    (hB ⟨(rawProxyUnitClip z.1,rawProxyUnitClip z.2),
      ⟨raw_proxy_unit_clip_mem _,raw_proxy_unit_clip_mem _⟩,rfl⟩).trans (le_max_right _ _)
  have hI : Integrable G μ := (integrable_const (max 0 B)).mono'
    ((hF₀.measurable.indicator native_source_time_triangle_measurable).aestronglyMeasurable) (by
      filter_upwards [] with z
      by_cases hz : z∈nativeSourceTimeTriangle
      · simpa only [G,Set.indicator_of_mem hz] using hF₀b z
      · change ‖(nativeSourceTimeTriangle.indicator F₀) z‖ ≤ max 0 B
        rw [Set.indicator_of_not_mem hz,norm_zero]
        exact le_max_left _ _)
  have hEq : (∫ z in nativeSourceTimeTriangle,F z ∂μ)=∫ z,G z ∂μ := by
    rw [←MeasureTheory.integral_indicator native_source_time_triangle_measurable]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [native_source_unit_square_both] with z hz
    by_cases hZ : z∈nativeSourceTimeTriangle
    · simp only [G,Set.indicator_of_mem hZ,hClip z
        ⟨⟨hz.1.1.le,hz.1.2⟩,⟨hz.2.1.le,hz.2.2⟩⟩]
    · simp only [G,Set.indicator_of_not_mem hZ]
  have hInner (t : ℝ) (ht : t∈Ioc (0:ℝ) 1) :
      (∫ s,G (t,s) ∂clockMeasure)=rawProxyMovingIntegral F t := by
    have ht' : t∈Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
    have hFn : (fun s=>G (t,s)) = (Iic t).indicator (fun s=>F₀ (t,s)) := by
      funext s
      by_cases hs : s≤t
      · simp only [G,Set.indicator_of_mem (show (t,s)∈nativeSourceTimeTriangle from hs),
          Set.indicator_of_mem (show s∈Iic t from hs)]
      · simp only [G,Set.indicator_of_not_mem (show (t,s)∉nativeSourceTimeTriangle from hs),
          Set.indicator_of_not_mem (show s∉Iic t from hs)]
    rw [hFn,MeasureTheory.integral_indicator measurableSet_Iic,raw_proxy_moving_integral_eq F ht',
      intervalIntegral.integral_of_le ht'.1]
    change (∫ s,F₀ (t,s) ∂(volume.restrict (Ioc 0 1)).restrict (Iic t)) =
      ∫ s in Ioc (0:ℝ) t,F (t,s)
    rw [Measure.restrict_restrict measurableSet_Iic]
    have hA : Iic t ∩ Ioc (0:ℝ) 1=Ioc (0:ℝ) t := by
      ext s
      constructor
      · exact fun hs=>⟨hs.2.1,hs.1⟩
      · exact fun hs=>⟨hs.2,hs.1,hs.2.trans ht.2⟩
    rw [hA]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    exact hClip (t,s) ⟨ht',⟨hs.1.le,hs.2.trans ht.2⟩⟩
  change (∫ z in nativeSourceTimeTriangle,F z ∂μ)=_
  rw [hEq,integral_prod G hI,intervalIntegral.integral_of_le zero_le_one]
  change (∫ t in Ioc (0:ℝ) 1,∫ s,G (t,s) ∂clockMeasure) =
    ∫ t in Ioc (0:ℝ) 1,rawProxyMovingIntegral F t
  exact setIntegral_congr_fun measurableSet_Ioc hInner

#print axioms raw_proxy_triangle_fubini
end
end JSP960.TrueFourCycle
