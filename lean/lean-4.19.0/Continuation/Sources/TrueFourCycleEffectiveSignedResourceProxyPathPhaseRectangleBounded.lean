module

public import TrueFourCycleEffectiveSignedResourceProxyPathPhaseRectangleContinuous
public import Mathlib.MeasureTheory.Integral.Prod
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory intervalIntegral
open scoped Interval
noncomputable section

/-- Product integrability of a measurable bounded tape integrand uses
only two finite physical mark intervals; no continuity of the
hard-threshold indicator is presumed. -/
theorem effective_proxy_bounded_integrable_rectangle
    (F : ℝ→ℝ→ℝ) (hF : Measurable (Function.uncurry F))
    {a b C : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hC : ∀ x y,|F x y|≤C) :
    (∀ x∈Icc 0 a,IntervalIntegrable (F x) volume 0 b) ∧
    IntervalIntegrable (fun x=>∫ y in (0:ℝ)..b,F x y) volume 0 a := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 a)
  let ν : Measure ℝ := volume.restrict (Ioc 0 b)
  letI : IsFiniteMeasure μ := ⟨by simp [μ,Measure.restrict_apply,Real.volume_Ioc]⟩
  letI : IsFiniteMeasure ν := ⟨by simp [ν,Measure.restrict_apply,Real.volume_Ioc]⟩
  constructor
  · intro x _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
    change Integrable (F x) ν
    exact (integrable_const C).mono'
      (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y=>by simpa only [Real.norm_eq_abs] using hC x y)
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha]
    simp_rw [intervalIntegral.integral_of_le hb]
    change Integrable (fun x=>∫ y,F x y ∂ν) μ
    have hP : Integrable (Function.uncurry F) (μ.prod ν) :=
      (integrable_const C).mono' hF.aestronglyMeasurable
        (Filter.Eventually.of_forall fun z=>by
          simpa only [Function.uncurry,Real.norm_eq_abs] using hC z.1 z.2)
    exact hP.integral_prod_left

#print axioms effective_proxy_bounded_integrable_rectangle
end
end JSP960.TrueFourCycle
