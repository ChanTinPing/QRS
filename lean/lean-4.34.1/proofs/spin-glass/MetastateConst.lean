module

public import MetastateCovSwap
public import MetastateJoint
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
@[expose] public section

/-! # Almost sure constancy under finite independent resampling

For a cylinder on F, exchange the two sets of coordinates in F.
The observable stays on the first sample by its almost sure invariance,
and the event moves to the independent second sample. The resulting
factorization extends by uniqueness of finite measures.
-/

namespace FVGibbs.Metastate
open MeasureTheory FVExterior
open InfiniteExterior (Ω)
open scoped ENNReal
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : Ω → ℝ≥0∞}

private theorem factorization (hf : Measurable f)
    (h : ∀ F : Finset Key, ∀ᵐ z ∂(μ ν).prod (μ ν), f (resample F z.1 z.2) = f z.1)
    {A : Set Ω} (hA : A ∈ measurableCylinders (fun _ : Key => ℝ)) :
    (∫⁻ ω in A, f ω ∂μ ν) = (∫⁻ ω, f ω ∂μ ν) * μ ν A := by
  have ha := MeasurableSet.of_mem_measurableCylinders hA
  obtain ⟨F,U,_,hU⟩ := (mem_measurableCylinders A).mp hA
  have hev (z : Ω × Ω) : (exchange F z).1 ∈ A ↔ z.2 ∈ A := by
    rw [hU, mem_cylinder, mem_cylinder]
    have he : F.restrict (exchange F z).1 = F.restrict z.2 := by
      funext i
      exact ite_eq_left i.property
    rw [he]
  have hm : MeasurePreserving (@Prod.fst Ω Ω) ((μ ν).prod (μ ν)) (μ ν) :=
    measurePreserving_fst
  have hx := hm.comp (exchange_preserving ν F)
  have hi : Measurable (A.indicator (1 : Ω → ℝ≥0∞)) := measurable_one.indicator ha
  calc
    _ = ∫⁻ z, A.indicator f (exchange F z).1 ∂(μ ν).prod (μ ν) := by
      rw [← lintegral_indicator ha]
      exact (hx.lintegral_comp (hf.indicator ha)).symm
    _ = ∫⁻ z, f z.1 * A.indicator (1 : Ω → ℝ≥0∞) z.2 ∂(μ ν).prod (μ ν) := by
      refine lintegral_congr_ae ?_
      filter_upwards [h F] with z hz
      by_cases h₁ : z.2 ∈ A
      · rw [Set.indicator_of_mem ((hev z).mpr h₁), Set.indicator_of_mem h₁,
          Pi.one_apply, mul_one]
        exact hz
      · rw [Set.indicator_of_notMem (mt (hev z).mp h₁), Set.indicator_of_notMem h₁, mul_zero]
    _ = _ := by rw [lintegral_prod_mul hf.aemeasurable hi.aemeasurable, lintegral_indicator_one ha]

/-- The exceptional set may depend on F and no pointwise invariance is assumed. -/
theorem ae_constant (hf : Measurable f) (hb : ∀ ω, f ω ≤ 1)
    (h : ∀ F : Finset Key, ∀ᵐ z ∂(μ ν).prod (μ ν), f (resample F z.1 z.2) = f z.1) :
    ∀ᵐ ω ∂μ ν, f ω = ∫⁻ u, f u ∂μ ν := by
  let c := ∫⁻ u, f u ∂μ ν
  have hc : c ≤ 1 := (lintegral_mono hb).trans (by simp)
  have hfin : IsFiniteMeasure ((μ ν).withDensity f) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hc.trans_lt ENNReal.one_lt_top
  change f =ᵐ[μ ν] (fun _ => c)
  apply (withDensity_eq_iff_of_sigmaFinite hf.aemeasurable aemeasurable_const).mp
  rw [withDensity_const]
  refine ext_of_generate_finite _ generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders ?_ ?_
  · intro A hA
    rw [withDensity_apply _ (MeasurableSet.of_mem_measurableCylinders hA),
      _root_.smul_apply, smul_eq_mul]
    exact factorization hf h hA
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, _root_.smul_apply,
      smul_eq_mul, measure_univ, mul_one]

end
end FVGibbs.Metastate
