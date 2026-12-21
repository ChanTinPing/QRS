module

public import TrueFourCycleEffectiveMixedPositiveOccupiedSpoke
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Matrix MeasureTheory
open scoped Interval
noncomputable section
variable {I : Type*}

/-- The two-clock finite phase terms, with separately integrated marks,
use exactly the entry-integral matrix on the occupied operator's
closed rectangle. No diagonal correction or endpoint atom is added. -/
theorem effective_two_clock_entry_integral (F : ℝ×ℝ → Matrix I I ℝ)
    (hF : Continuous F) {U V : ℝ} (hU : 0≤U) (hV : 0≤V) (a b : I) :
    (∫ x in (0:ℝ)..U,∫ y in (0:ℝ)..V,F (x,y) a b) =
      effectiveEntryIntegral (volume.restrict (Icc 0 U ×ˢ Icc 0 V)) F a b := by
  let f := fun z : ℝ×ℝ=>F z a b
  have hf : Continuous f := (continuous_apply b).comp ((continuous_apply a).comp hF)
  have hI : Integrable f ((volume.restrict (Icc (0:ℝ) U)).prod (volume.restrict (Icc (0:ℝ) V))) := by
    rw [Measure.prod_restrict]
    exact hf.continuousOn.integrableOn_compact (μ:=volume.prod volume)
      (isCompact_Icc.prod isCompact_Icc)
  change (∫ x in (0:ℝ)..U,∫ y in (0:ℝ)..V,f (x,y)) =
    ∫ z,f z ∂((volume.prod volume).restrict (Icc 0 U ×ˢ Icc 0 V))
  rw [←Measure.prod_restrict,integral_prod f hI]
  simp only [intervalIntegral.integral_of_le hU,intervalIntegral.integral_of_le hV,
    integral_Icc_eq_integral_Ioc]

#print axioms effective_two_clock_entry_integral
end
end JSP960.TrueFourCycle
