module

public import TrueFourCycleNativeOldPinMarginal
public import TrueFourCycleOrderedPartialCombined
@[expose] public section

/-! Mixed old/fresh marks use one ordered simplex. The old side
need only have a dominated *marginal* of its accepted-cell pin
tuple; the fresh side can then be measured with a domain depending
on those observed pins. -/
namespace JSP960.TrueFourCycle
open MeasureTheory Set
open scoped ENNReal
noncomputable section

theorem mixed_late_integral_via_actual_old_pin_density
    {Y O F : Type*} [MeasurableSpace Y] [MeasurableSpace O] [MeasurableSpace F]
    (θ : Measure Y) (μO : Measure O) (μF : Measure F) [SFinite μO] [SFinite μF]
    (oldPins : Y→O) (hPin : Measurable oldPins)
    (oldWeight : O→ℝ≥0∞) (_hOW : Measurable oldWeight)
    (newWeight : F→ℝ≥0∞) (_hNW : Measurable newWeight)
    (hOld : Measure.map oldPins θ≤μO.withDensity oldWeight)
    (allowed : Set (O×F)) (hAllowed : MeasurableSet allowed)
    (actualLate : Y→ℝ≥0∞)
    (hLate : ∀ x,actualLate x≤∫⁻ t in Prod.mk (oldPins x) ⁻¹' allowed,newWeight t ∂μF) :
    (∫⁻ x,actualLate x ∂θ)≤((μO.withDensity oldWeight).prod (μF.withDensity newWeight)) allowed := by
  let ν := μF.withDensity newWeight
  let f : O→ℝ≥0∞ := fun u=>ν (Prod.mk u⁻¹' allowed)
  have hFM : Measurable f := measurable_measure_prodMk_left hAllowed
  have hMid (x : Y) : actualLate x≤f (oldPins x) := by
    have hS : MeasurableSet (Prod.mk (oldPins x) ⁻¹' allowed) :=
      (measurable_const.prodMk measurable_id) hAllowed
    change actualLate x≤(μF.withDensity newWeight) (Prod.mk (oldPins x) ⁻¹' allowed)
    rw [withDensity_apply _ hS]
    exact hLate x
  calc
    _ ≤ ∫⁻ x,f (oldPins x) ∂θ := lintegral_mono hMid
    _ = ∫⁻ u,f u ∂(Measure.map oldPins θ) := (lintegral_map hFM hPin).symm
    _ ≤ ∫⁻ u,f u ∂(μO.withDensity oldWeight) := lintegral_mono' hOld le_rfl
    _ = _ := (Measure.prod_apply hAllowed).symm

end
end JSP960.TrueFourCycle

