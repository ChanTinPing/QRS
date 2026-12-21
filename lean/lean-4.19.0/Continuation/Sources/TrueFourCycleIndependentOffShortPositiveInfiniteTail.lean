module

public import TrueFourCycleIndependentOffShortReleaseCutCost
public import Mathlib.Analysis.Normed.Algebra.Exponential
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset
open scoped Topology BigOperators
noncomputable section

/-- Infinite positive clock tail. Pass to the limit on filtered partial
sums; this is not a finite cutoff substituted for an infinite tail. -/
theorem off_short_positive_tsum_tail (J : ℕ) (x : ℝ) (hx : 0≤x) :
    (∑' k : ℕ, if J≤k then x^k/(k.factorial:ℝ) else 0) ≤
      (2:ℝ)⁻¹^J*Real.exp (2*x) := by
  let f (k : ℕ) := if J≤k then x^k/(k.factorial:ℝ) else 0
  have hP : Summable (fun k : ℕ=>x^k/(k.factorial:ℝ)) :=
    (NormedSpace.expSeries_div_hasSum_exp ℝ x).summable
  have hf : Summable f := Summable.of_nonneg_of_le (fun k=>by unfold f; split <;> positivity)
    (fun k=>by unfold f; split; exact le_rfl; positivity) hP
  change (∑' k,f k) ≤ _
  apply le_of_tendsto hf.hasSum.tendsto_sum_nat
  apply Eventually.of_forall
  intro n
  have hCut := off_fresh_short_trunk_tail_finite J n x hx
  have hExp := Real.sum_le_exp_of_nonneg (show 0≤2*x by positivity) n
  rw [Finset.sum_filter] at hCut
  exact hCut.trans (mul_le_mul_of_nonneg_left hExp (by positivity))

end
end JSP960.TrueFourCycle
