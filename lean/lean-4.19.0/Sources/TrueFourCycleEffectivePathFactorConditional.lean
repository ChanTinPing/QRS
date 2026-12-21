module

public import TrueFourCycleEffectiveDeadlineRectangle
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset
open scoped BigOperators
noncomputable section

/-- At a same-mark meeting the raw lifetime Jacobian must be counted
once. The two spoke deadlines may each be dominated by a different
earlier mark; the surviving multiplicative factor at the common side
is the single tail, not its square. -/
theorem effective_shared_factor_conditional_product {I : Type*} [Fintype I] [DecidableEq I]
    (ν : I→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)]
    (l r d : I→Option ℝ) (j : I) (t : ℝ)
    (hl : l j=some t) (hr : r j=some t)
    (hd : ∀ i≠j, effectiveDeadlineMerge (l i) (r i)=d i) :
    (∏ i,effectiveDeadlineTail (ν i) (effectiveDeadlineMerge (l i) (r i))) =
    offLifetimeTail (ν j) t * ∏ i∈univ.erase j,effectiveDeadlineTail (ν i) (d i) := by
  rw [←prod_erase_mul _ (fun i=>effectiveDeadlineTail (ν i)
    (effectiveDeadlineMerge (l i) (r i))) (mem_univ j)]
  rw [hl,hr]
  have hEq : (∏ i∈univ.erase j,effectiveDeadlineTail (ν i)
      (effectiveDeadlineMerge (l i) (r i))) =
      ∏ i∈univ.erase j,effectiveDeadlineTail (ν i) (d i) :=
    prod_congr rfl (fun i hi=>by rw [hd i (ne_of_mem_erase hi)])
  rw [hEq]
  simp [effectiveDeadlineMerge,effectiveDeadlineTail,effectiveDeadlineSet,offLifetimeTail,mul_comm]

theorem effective_merge_of_earlier_order {x y : ℝ} (h : x≤y) :
    effectiveDeadlineMerge (some x) (some y)=some y := by
  simp [effectiveDeadlineMerge,max_eq_right h]

#print axioms effective_shared_factor_conditional_product
end
end JSP960.TrueFourCycle
