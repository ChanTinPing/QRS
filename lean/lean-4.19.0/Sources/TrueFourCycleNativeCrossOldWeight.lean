module

public import TrueFourCycleNativeStoppedNamedKernel
@[expose] public section

/-! The measured old pin law need not have charged both lanes.
A real fresh row may pay some of the old-clock weight. Its
conditional bound multiplies the old marginal before the single
joint clock integral. -/
namespace JSP960.TrueFourCycle
open MeasureTheory Set
open scoped ENNReal
noncomputable section

theorem old_pin_density_combines_with_fresh_payment_at_old_pins
    {Y O F : Type*} [MeasurableSpace Y] [MeasurableSpace O] [MeasurableSpace F]
    (θ : Measure Y) (μO : Measure O) (μF : Measure F) [SFinite μO] [SFinite μF]
    (pin : Y→O) (hPin : Measurable pin)
    (u fromLate w : O→ℝ≥0∞) (hu : Measurable u) (hf : Measurable fromLate) (hw : Measurable w)
    (v : F→ℝ≥0∞)
    (hOld : Measure.map pin θ≤μO.withDensity u)
    (hCombined : ∀ x,u x*fromLate x≤w x)
    (allowed : Set (O×F)) (hAllowed : MeasurableSet allowed)
    (actualLate : Y→ℝ≥0∞)
    (hLate : ∀ y,actualLate y≤fromLate (pin y)*
      ∫⁻ t in Prod.mk (pin y) ⁻¹'allowed,v t ∂μF) :
    (∫⁻ y,actualLate y ∂θ)≤((μO.withDensity w).prod (μF.withDensity v)) allowed := by
  let ν := μF.withDensity v
  let f : O→ℝ≥0∞ := fun x=>ν (Prod.mk x ⁻¹'allowed)
  have hm : Measurable f := measurable_measure_prodMk_left hAllowed
  have hk : Measurable (fun x=>fromLate x*f x) := hf.mul hm
  have he (x : O) : f x=∫⁻ t in Prod.mk x ⁻¹'allowed,v t ∂μF :=
    withDensity_apply _ ((measurable_const.prodMk measurable_id) hAllowed)
  calc
    _ ≤ ∫⁻ y,fromLate (pin y)*f (pin y) ∂θ := lintegral_mono (fun y=>by rw [he]; exact hLate y)
    _ = ∫⁻ x,fromLate x*f x ∂(Measure.map pin θ) := (lintegral_map hk hPin).symm
    _ ≤ ∫⁻ x,fromLate x*f x ∂(μO.withDensity u) := lintegral_mono' hOld le_rfl
    _ = ∫⁻ x,u x*(fromLate x*f x) ∂μO := lintegral_withDensity_eq_lintegral_mul μO hu hk
    _ ≤ ∫⁻ x,w x*f x ∂μO := lintegral_mono (fun x=>by rw [←mul_assoc]; exact mul_le_mul_right' (hCombined x) _)
    _ = ∫⁻ x,f x ∂(μO.withDensity w) := (lintegral_withDensity_eq_lintegral_mul μO hw hm).symm
    _ = _ := (Measure.prod_apply hAllowed).symm

end
end JSP960.TrueFourCycle

