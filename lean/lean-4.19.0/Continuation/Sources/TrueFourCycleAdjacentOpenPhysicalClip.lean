module

-- Source-only recovery draft: remove only the null endpoints of the literal central clocks.
public import TrueFourCycleEffectiveSharedSpokeTimeChange
public import TrueFourCycleEffectiveSharedFactorWholeWalk
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory
open scoped Interval
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

private theorem adjacent_unit_clock_clip_inter (t : ℝ) (ht : t ≤ 1) :
    Ioc (0:ℝ) 1 ∩ Iio t = Ioo 0 t := by
  ext z
  constructor
  · exact fun h=>⟨h.1.1,h.2⟩
  · exact fun h=>⟨⟨h.1,h.2.le.trans ht⟩,h.2⟩

/-- A shared physical face uses a single clock, restricted to the
minimum of the two horizons; both strict inequalities are kept. -/
theorem adjacent_open_one_clock_exact_interval {t s : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) (f : ℝ→ℝ) :
    (∫ z, if z < t ∧ z < s then f z else 0 ∂effectiveClock) =
      ∫ z in (0:ℝ)..min t s,f z := by
  let C := Iio (min t s)
  have hC : MeasurableSet C := measurableSet_Iio
  have hCut : (fun z : ℝ=>if z < t ∧ z < s then f z else 0)=C.indicator f := by
    funext z
    simp only [C,indicator,mem_Iio,lt_min_iff]
  rw [hCut]
  change (∫ z in Ioc (0:ℝ) 1,C.indicator f z) = _
  rw [setIntegral_indicator hC,show Ioc (0:ℝ) 1 ∩ C=Ioo 0 (min t s) from
    adjacent_unit_clock_clip_inter _ ((min_le_left _ _).trans ht.2),
    ←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (le_min ht.1 hs.1)]

/-- The shared spoke uses two distinct marks. Restrict and split the
two iid unit clocks without identifying them or multiplying by a
diagonal clock mass. Equality holds even when one horizon is zero. -/
theorem adjacent_open_two_clocks_exact_rectangle {t s : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) (f : ℝ×ℝ→ℝ) (hf : Continuous f) :
    (∫ (z : ℝ×ℝ),if z.1 < t ∧ z.2 < s then f z else 0 ∂effectiveClock.prod effectiveClock) =
      ∫ x in (0:ℝ)..t,∫ y in (0:ℝ)..s,f (x,y) := by
  let μ : Measure ℝ := volume
  let C := Iio t ×ˢ Iio s
  have hC : MeasurableSet C := measurableSet_Iio.prod measurableSet_Iio
  have hCut : (fun z : ℝ×ℝ=>if z.1 < t ∧ z.2 < s then f z else 0)=C.indicator f := by
    funext z
    simp only [C,indicator,mem_prod,mem_Iio]
  rw [hCut,integral_indicator hC]
  have hR : (effectiveClock.prod effectiveClock).restrict C =
      (μ.restrict (Ioo 0 t)).prod (μ.restrict (Ioo 0 s)) := by
    change ((μ.restrict (Ioc 0 1)).prod (μ.restrict (Ioc 0 1))).restrict C = _
    rw [Measure.prod_restrict,Measure.restrict_restrict hC,
      show C ∩ (Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1)=Ioo 0 t ×ˢ Ioo 0 s from by
        ext z
        rcases z with ⟨x,y⟩
        simp only [C,mem_inter_iff,mem_prod,mem_Iio,mem_Ioc,mem_Ioo]
        constructor
        · rintro ⟨⟨hxt,hys⟩,⟨⟨hx,_⟩,⟨hy,_⟩⟩⟩
          exact ⟨⟨hx,hxt⟩,⟨hy,hys⟩⟩
        · rintro ⟨⟨hx,hxt⟩,⟨hy,hys⟩⟩
          exact ⟨⟨hxt,hys⟩,⟨⟨hx,hxt.le.trans ht.2⟩,⟨hy,hys.le.trans hs.2⟩⟩⟩,
      Measure.prod_restrict]
  change (∫ z,f z ∂(effectiveClock.prod effectiveClock).restrict C) = _
  rw [hR]
  have hI : Integrable f ((μ.restrict (Ioo 0 t)).prod (μ.restrict (Ioo 0 s))) := by
    rw [Measure.prod_restrict]
    exact (hf.continuousOn.integrableOn_compact (μ:=μ.prod μ)
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [integral_prod f hI]
  change (∫ x in Ioo (0:ℝ) t,∫ y in Ioo (0:ℝ) s,f (x,y))=_
  simp only [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le hs.1,
    integral_Ioc_eq_integral_Ioo]

#print axioms adjacent_open_one_clock_exact_interval
#print axioms adjacent_open_two_clocks_exact_rectangle
end
end JSP960.TrueFourCycle
