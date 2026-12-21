module

public import TrueFourCycleEffectivePathCovariance
@[expose] public section

/-! A two-colour effective core has one genuinely separate passive
root. The product-subtracted three-root source keeps its mean as
a multiplier of the active covariance; it does not vanish merely
because the third cumulant does. -/
namespace JSP960.TrueFourCycle
open MeasureTheory
noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem effective_third_root_factor_exact
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f g : X → ℝ) (h : Y → ℝ) :
    (∫ z : X × Y, f z.1*g z.1*h z.2 ∂μ.prod ν) -
      (∫ z : X × Y, f z.1 ∂μ.prod ν)*(∫ z : X × Y, g z.1 ∂μ.prod ν)*
      (∫ z : X × Y, h z.2 ∂μ.prod ν) =
      effectiveReadCov μ f g*(∫ y,h y ∂ν) := by
  have hL (k : X → ℝ) : (∫ z : X × Y,k z.1 ∂μ.prod ν) = ∫ x,k x ∂μ := by
    simpa using integral_prod_mul (μ := μ) (ν := ν) k (fun _ => (1:ℝ))
  have hR : (∫ z : X × Y,h z.2 ∂μ.prod ν) = ∫ y,h y ∂ν := by
    simpa using integral_prod_mul (μ := μ) (ν := ν) (fun _ => (1:ℝ)) h
  rw [hL f,hL g,hR,integral_prod_mul (μ := μ) (ν := ν) (fun x => f x*g x) h]
  unfold effectiveReadCov
  ring

end
end JSP960.TrueFourCycle
