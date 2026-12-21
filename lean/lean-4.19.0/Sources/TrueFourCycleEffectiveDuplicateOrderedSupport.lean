module

public import TrueFourCycleEffectiveDuplicateOccupiedIntegral
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset Set MeasureTheory
open scoped BigOperators
noncomputable section

theorem effective_duplicate_two_order_support (k : ℕ) (U V : ℝ) :
    ∀ᵐ z ∂((effectiveOrderedPhaseMeasure (k+1) U).prod (effectiveOrderedPhaseMeasure (k+1) V)),
      0≤z.1 0 ∧ z.1 0≤U ∧ 0≤z.2 0 ∧ z.2 0≤V := by
  unfold effectiveOrderedPhaseMeasure
  rw [Measure.prod_restrict]
  have hmU : MeasurableSet {x : Fin (k+1)→ℝ | EffectiveOrderedMarkWindow x (k+1) 0 U} :=
    effective_ordered_arm_window_measurable 0 U
  have hmV : MeasurableSet {x : Fin (k+1)→ℝ | EffectiveOrderedMarkWindow x (k+1) 0 V} :=
    effective_ordered_arm_window_measurable 0 V
  filter_upwards [ae_restrict_mem (hmU.prod hmV)] with z hz
  exact ⟨(hz.1.2 0 (Fin.isLt 0)).le,(hz.1.1.1 0 (Fin.isLt 0)).le,
    (hz.2.2 0 (Fin.isLt 0)).le,(hz.2.1.1 0 (Fin.isLt 0)).le⟩

theorem effective_ordered_phase_product_mass (k : ℕ) {U V : ℝ} (hU : 0≤U) (hV : 0≤V) :
    ((effectiveOrderedPhaseMeasure k U).prod (effectiveOrderedPhaseMeasure k V)).real Set.univ =
      (U^k/(k.factorial:ℝ))*(V^k/(k.factorial:ℝ)) := by
  have h : (Set.univ : Set ((Fin k→ℝ)×(Fin k→ℝ)))=Set.univ ×ˢ Set.univ := Set.univ_prod_univ.symm
  rw [Measure.real,h,Measure.prod_prod,ENNReal.toReal_mul]
  exact congrArg₂ (·*·) (effective_ordered_phase_measure_real k hU)
    (effective_ordered_phase_measure_real k hV)

#print axioms effective_duplicate_two_order_support
end
end JSP960.TrueFourCycle

