module

public import TrueFourCycleEffectiveMixedPositiveOccupiedFace
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Matrix MeasureTheory
open scoped Interval
noncomputable section
variable {I : Type*}

/-- The finite one-clock charts use interval integrals; the occupied
operator bounds use entry integrals on the closed phase interval.
The starting endpoint has zero volume, including at cut zero. -/
theorem effective_one_clock_entry_integral (F : ℝ → Matrix I I ℝ)
    {U V : ℝ} (hU : 0≤U) (hV : 0≤V) (a b : I) :
    (∫ s in (0:ℝ)..min U V,F s a b) =
      effectiveEntryIntegral (volume.restrict (Icc 0 (min U V))) F a b := by
  rw [intervalIntegral.integral_of_le (le_min hU hV)]
  change (∫ s in Ioc (0:ℝ) (min U V),F s a b) =
      ∫ s in Icc (0:ℝ) (min U V),F s a b
  exact integral_Icc_eq_integral_Ioc.symm

#print axioms effective_one_clock_entry_integral
end
end JSP960.TrueFourCycle
