module

public import TrueFourCycleEffectiveMixedTwoSourceBudget
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset MeasureTheory Set
open scoped BigOperators Interval
noncomputable section

/-- Effective active and neutral half-braces are summed separately over the
same owned-core roster. Their optional passive multiplier is outside both
inner sums. The outer absolute values are taken before summing the anchors. -/
def effectiveMixedGroupedAbs {I J : Type*} (anchors : Finset I) (cores : I→Finset J)
    (a c : I→J→ℝ) (b : I→ℝ) : ℝ :=
  ∑ j∈anchors, |(∑ x∈cores j,a j x)+b j*(∑ x∈cores j,c j x)|

theorem effective_mixed_grouped_passive_budget {I J : Type*} (anchors : Finset I)
    (cores : I→Finset J) (a c : I→J→ℝ) (b : I→ℝ) {Q : ℝ}
    (hb : ∀ j∈anchors,|b j|≤2*Q) :
    effectiveMixedGroupedAbs anchors cores a c b ≤
      (∑ j∈anchors, |∑ x∈cores j,a j x|)+2*Q*(∑ j∈anchors, |∑ x∈cores j,c j x|) := by
  unfold effectiveMixedGroupedAbs
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj=>?_ 
  exact (abs_add_le _ _).trans (add_le_add_left
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hb j hj) (abs_nonneg _)) _)

theorem effective_mixed_grouped_normalized_integral {I J : Type*} (anchors : Finset I)
    (cores : I→Finset J) (a c : ℝ→I→J→ℝ) (b : ℝ→I→ℝ)
    {h U A : ℝ} (hh : 0<h) (hU : 0≤U)
    (ha : ∀ j∈anchors,∀ x∈cores j,Continuous (fun s=>a s j x))
    (hc : ∀ j∈anchors,∀ x∈cores j,Continuous (fun s=>c s j x))
    (hb : ∀ v∈Icc 0 U,∀ j∈anchors,|b (effectiveLinkPhysicalTime h v) j|≤2*Real.exp (-U))
    (hbC : ∀ j∈anchors,Continuous (fun s=>b s j))
    (hBound : ∀ v∈Icc 0 U,
      let s := effectiveLinkPhysicalTime h v
      (∑ j∈anchors,|∑ x∈cores j,a s j x|)+2*Real.exp (-U)*(∑ j∈anchors,|∑ x∈cores j,c s j x|) ≤
        A*h*Real.exp (-U)*(Real.exp (-v))^2*Real.exp (2*U)) :
    (∫ s in (0:ℝ)..effectiveLinkPhysicalTime h U,
      effectiveMixedGroupedAbs anchors cores (a s) (c s) (b s)/(h*Real.exp (-U))) ≤
        (A/h)*U*Real.exp (2*U) := by
  let f := fun s=>effectiveMixedGroupedAbs anchors cores (a s) (c s) (b s)
  have hf : Continuous f := by
    unfold f effectiveMixedGroupedAbs
    apply continuous_finset_sum _ 
    intro j hj
    exact ((continuous_finset_sum _ (ha j hj)).add
      ((hbC j hj).mul (continuous_finset_sum _ (hc j hj)))).abs
  have h₀ : ∀ v∈Icc 0 U,
      f (effectiveLinkPhysicalTime h v)+2*Real.exp (-U)*(fun _ : ℝ=>(0:ℝ)) (effectiveLinkPhysicalTime h v) ≤
        A*h*Real.exp (-U)*(Real.exp (-v))^2*Real.exp (2*U) := by
    intro v hv
    simp only [mul_zero,add_zero]
    exact (effective_mixed_grouped_passive_budget anchors cores _ _ _ (hb v hv)).trans (hBound v hv)
  have h := effective_mixed_two_source_normalized_budget hh hU f (fun _=>0) hf continuous_const h₀
  simpa only [mul_zero,add_zero] using h

#print axioms effective_mixed_grouped_normalized_integral
end
end JSP960.TrueFourCycle

