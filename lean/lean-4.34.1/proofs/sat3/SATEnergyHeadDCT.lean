module

public import SATEnergyHeadTest
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section

/-! Integrable total mass controls every finite-head perspective. -/
noncomputable section
open scoped Classical ENNReal NNReal Topology BoundedContinuousFunction
open Filter Finset MeasureTheory
namespace Response.SATModel.ReverseReport
variable {W J X : Type} [Countable W] [MeasurableSpace X]

theorem head_integral_lim (μ : Measure X) (r : W → J) (a : X → W → ℝ≥0∞)
    (ha : ∀ w, Measurable (fun x => a x w)) (hi : (∫⁻ x,∑' w,a x w ∂μ) ≠ ∞)
    (g : CompactPosterior J →ᵇ ℝ) :
    Tendsto (fun T : Finset W => ∫ x, finiteLikelihoodWeightedReport (fun w : ↥T => r w)
      g (fun w => (a x w).toNNReal) ∂μ) atTop
        (𝓝 (∫ x, (∑' w,a x w).toReal * g (countableRead r (a x)) ∂μ)) := by
  have hm : Measurable (fun x => ∑' w,a x w) := Measurable.tsum ha
  have hfin := ae_lt_top hm hi
  apply tendsto_integral_filter_of_dominated_convergence (fun x => (∑' w,a x w).toReal * ‖g‖)
  · filter_upwards with T
    have he : Measurable (fun x => fun w : ↥T => (a x w).toNNReal) :=
      Measurable.of_eval (fun w => (ha w).ennreal_toNNReal)
    exact ((finiteLikelihoodWeightedReport_continuous (fun w : ↥T => r w) g).measurable.comp he).aestronglyMeasurable
  · filter_upwards with T
    filter_upwards [hfin] with x hx
    rw [finiteLikelihoodWeightedReport,norm_mul,Real.norm_eq_abs,abs_of_nonneg (finiteLikelihoodTotal_nonneg _)]
    refine mul_le_mul ?_ (g.norm_coe_le_norm _) (norm_nonneg _) ENNReal.toReal_nonneg
    simp only [finiteLikelihoodTotal,coe_tonn]
    have he : ∑ w : ↥T, (a x w).toReal = ∑ w ∈ T, (a x w).toReal :=
      sum_coe_sort T (fun w => (a x w).toReal)
    rw [he,← ENNReal.toReal_sum (fun w _ => ((_root_.le_tsum (α := ENNReal) (f:=a x) w).trans_lt hx).ne)]
    exact ENNReal.toReal_mono hx.ne ((_root_.sum_le_tsum (α := ENNReal)) T)
  · exact (integrable_toReal_of_lintegral_ne_top hm.aemeasurable hi).mul_const _
  · filter_upwards [hfin] with x hx
    exact head_test_lim r (a x) hx.ne g

#print axioms head_integral_lim
end Response.SATModel.ReverseReport
