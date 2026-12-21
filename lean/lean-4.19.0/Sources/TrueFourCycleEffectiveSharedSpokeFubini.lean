module

public import TrueFourCycleEffectiveSharedSpokeClockSplit
public import TrueFourCycleEffectiveSharedMarkFubini
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory
noncomputable section

/-- The two terminal rim clocks are physical, distinct coordinates.
The shared spoke factor still depends on both, so it is kept inside
the outer double integral. -/
theorem effective_two_time_spoke_conditional_fubini
    {X A B Y : Type*} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Y]
    (μ : Measure X) (η : Measure A) (ξ : Measure B) (ν : Measure Y)
    [SFinite μ] [SFinite η] [SFinite ξ] [SFinite ν]
    (f : A→X→ℝ) (g : B→Y→ℝ) (c : A→B→ℝ)
    (h : Integrable (fun w : X×(A×(B×Y))=>c w.2.1 w.2.2.1*f w.2.1 w.1*g w.2.2.1 w.2.2.2)
      (μ.prod (η.prod (ξ.prod ν)))) :
    (∫ w : X×(A×(B×Y)), c w.2.1 w.2.2.1*f w.2.1 w.1*g w.2.2.1 w.2.2.2
      ∂μ.prod (η.prod (ξ.prod ν))) =
      ∫ a,∫ b,c a b*(∫ x,f a x ∂μ)*(∫ y,g b y ∂ν) ∂ξ ∂η := by
  rw [integral_prod_symm _ h,integral_prod _ h.integral_prod_right]
  apply integral_congr_ae
  filter_upwards [h.integral_prod_right.prod_right_ae] with a ha
  rw [integral_prod _ ha]
  apply integral_congr_ae
  filter_upwards [] with b
  simp_rw [integral_mul_const,integral_const_mul]

#print axioms effective_two_time_spoke_conditional_fubini
end
end JSP960.TrueFourCycle
