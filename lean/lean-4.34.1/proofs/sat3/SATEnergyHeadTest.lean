module

public import SATEnergyCountableRead
public import SATReverseActualFiniteWordLimit
@[expose] public section

/-! Exhausting the output law by finite heads.
We approximate the likelihood-weighted test, not a naked Bayes ratio. -/
noncomputable section
open scoped Classical ENNReal NNReal Topology BoundedContinuousFunction
open Filter Finset MeasureTheory
namespace Response.SATModel.ReverseReport
variable {W J : Type}

theorem coe_tonn (a : ℝ≥0∞) : (a.toNNReal : ℝ) = a.toReal := rfl

theorem head_tot_lim (a : W → ℝ≥0∞) (h : (∑' w,a w) ≠ ∞) :
    Tendsto (fun T : Finset W => ∑ w ∈ T,(a w).toReal) atTop (𝓝 (∑' w,a w).toReal) := by
  rw [ENNReal.tsum_toReal_eq (fun w => ne_top_of_le_ne_top h (_root_.le_tsum (α := ENNReal) (f:=a) w))]
  exact ENNReal.hasSum_toReal h

theorem head_read_lim (r : W → J) (a : W → ℝ≥0∞) (h : (∑' w,a w) ≠ ∞)
    (h0 : (∑' w,a w) ≠ 0) :
    Tendsto (fun T : Finset W => finiteOutgoingPosterior (fun w : ↥T => r w)
      (fun w => (a w).toNNReal)) atTop (𝓝 (countableRead r a)) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_subtype_rng.mpr
  let b := fun w => if r w = j then a w else 0
  have hb : (∑' w,b w) ≠ ∞ := ne_top_of_le_ne_top h
    ((_root_.tsum_le_tsum (α := ENNReal)) fun w => by unfold b; split <;> simp)
  have hh := (head_tot_lim b hb).div (head_tot_lim a h) (ENNReal.toReal_ne_zero.mpr ⟨h0,h⟩)
  change Tendsto (fun T : Finset W => finiteLikelihoodAt (fun w : ↥T => r w) j
      (fun w => (a w).toNNReal) / finiteLikelihoodTotal (fun w : ↥T => (a w).toNNReal))
      atTop (𝓝 (binMass r a j / ∑' w,a w).toReal)
  rw [ENNReal.toReal_div]
  apply hh.congr'
  filter_upwards with T
  simp only [Pi.div_apply,finiteLikelihoodAt,finiteLikelihoodTotal,b,apply_ite ENNReal.toReal,
    ENNReal.toReal_zero,coe_tonn]
  rw [← sum_coe_sort T (fun w => if r w = j then (a w).toReal else 0),
      ← sum_coe_sort T (fun w => (a w).toReal)]

theorem head_test_lim (r : W → J) (a : W → ℝ≥0∞) (h : (∑' w,a w) ≠ ∞)
    (g : CompactPosterior J →ᵇ ℝ) :
    Tendsto (fun T : Finset W => finiteLikelihoodWeightedReport (fun w : ↥T => r w)
      g (fun w => (a w).toNNReal)) atTop
        (𝓝 ((∑' w,a w).toReal * g (countableRead r a))) := by
  by_cases h0 : (∑' w,a w) = 0
  · have hz : ∀ w, a w = 0 := fun w => nonpos_iff_eq_zero.mp ((_root_.le_tsum (α := ENNReal) (f:=a) w).trans h0.le)
    simp [finiteLikelihoodWeightedReport,finiteLikelihoodTotal,hz]
  have hh := (head_tot_lim a h).mul (g.continuous.continuousAt.tendsto.comp (head_read_lim r a h h0))
  apply hh.congr'
  filter_upwards with T
  simp only [finiteLikelihoodWeightedReport,finiteLikelihoodTotal,coe_tonn,Function.comp_def]
  rw [← sum_coe_sort T (fun w => (a w).toReal)]

#print axioms head_test_lim
end Response.SATModel.ReverseReport
