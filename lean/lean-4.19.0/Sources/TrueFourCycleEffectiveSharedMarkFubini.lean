module

public import TrueFourCycleEffectiveSharedMarkClockProduct
public import Mathlib.MeasureTheory.Integral.Prod
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory
noncomputable section

/-- Integrate the two arms at the same fixed central mark. Relative
directions and endpoint horizons belong to the arm functions and are
not averaged independently across the shared coordinate. -/
theorem effective_shared_mark_conditional_fubini
    {X Z Y : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y]
    (μ : Measure X) (η : Measure Z) (ν : Measure Y) [SFinite μ] [SFinite η] [SFinite ν]
    (f : Z→X→ℝ) (g : Z→Y→ℝ) (c : Z→ℝ)
    (h : Integrable (fun w : X×(Z×Y)=>c w.2.1*f w.2.1 w.1*g w.2.1 w.2.2)
      (μ.prod (η.prod ν))) :
    (∫ w : X×(Z×Y),c w.2.1*f w.2.1 w.1*g w.2.1 w.2.2 ∂μ.prod (η.prod ν)) =
      ∫ z,c z*(∫ x,f z x ∂μ)*(∫ y,g z y ∂ν) ∂η := by
  rw [integral_prod_symm _ h,integral_prod _ h.integral_prod_right]
  apply integral_congr_ae
  filter_upwards [] with z
  simp_rw [integral_mul_const,integral_const_mul]

#print axioms effective_shared_mark_conditional_fubini
end
end JSP960.TrueFourCycle
