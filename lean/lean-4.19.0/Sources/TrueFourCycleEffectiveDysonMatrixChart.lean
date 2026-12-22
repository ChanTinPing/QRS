module

public import TrueFourCycleEffectiveDuhamelEntryChart
public import TrueFourCycleEffectiveDysonSolution
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory intervalIntegral
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem effective_ordered_dyson_matrix_recurrence
    (right : Bool) (a : ℝ) (F f : ℝ→EffectiveEucEnd I)
    (hF : Continuous F) (hf : Continuous f) (k : ℕ) (t : ℝ)
    (i j : I) :
    effectiveOperatorMatrix (orderedLinkDyson right a F f (k+1) t) i j =
      -(∫ s in a..t, (if right then
         effectiveOperatorMatrix (orderedLinkDyson right a F f k s)*effectiveOperatorMatrix (F s)
        else effectiveOperatorMatrix (F s)*effectiveOperatorMatrix (orderedLinkDyson right a F f k s)) i j) := by
  let g := orderedLinkDyson right a F f k
  have hg : Continuous g := orderedLinkDyson_continuous right a F f hF hf k
  let E := effectiveOpEntryCLM i j
  cases right
  · change E (∫ s in a..t,-(F s*g s)) =
      -(∫ s in a..t, (effectiveOperatorMatrix (F s)*effectiveOperatorMatrix (g s)) i j)
    rw [←E.intervalIntegral_comp_comm (f := fun s => -(F s * g s))
      ((hF.mul hg).neg.intervalIntegrable a t)]
    simp_rw [E,map_neg,show ∀ s, effectiveOpEntryCLM i j (F s*g s) =
      (effectiveOperatorMatrix (F s)*effectiveOperatorMatrix (g s)) i j from
        fun s=>congrFun (congrFun (effective_operator_matrix_mul (F s) (g s)) i) j]
    exact intervalIntegral.integral_neg
  · change E (∫ s in a..t,-(g s*F s)) =
      -(∫ s in a..t, (effectiveOperatorMatrix (g s)*effectiveOperatorMatrix (F s)) i j)
    rw [←E.intervalIntegral_comp_comm (f := fun s => -(g s * F s))
      ((hg.mul hF).neg.intervalIntegrable a t)]
    simp_rw [E,map_neg,show ∀ s, effectiveOpEntryCLM i j (g s*F s) =
      (effectiveOperatorMatrix (g s)*effectiveOperatorMatrix (F s)) i j from
        fun s=>congrFun (congrFun (effective_operator_matrix_mul (g s) (F s)) i) j]
    exact intervalIntegral.integral_neg

theorem effective_ordered_evolution_matrix_tsum
    (right : Bool) (a : ℝ) (F : ℝ→EffectiveEucEnd I)
    (hF : Continuous F) {C : ℝ} (hC : 0≤C) (hB : ∀ t,‖F t‖≤C) (t : ℝ)
    (i j : I) :
    effectiveOperatorMatrix (effectiveOrderedEvolution right a F t) i j =
      ∑' k,effectiveOperatorMatrix (orderedLinkDyson right a F (fun _=>1) k t) i j := by
  exact (effectiveOpEntryCLM i j).map_tsum
    (effective_ordered_dyson_summable right a F hF hC hB t)

#print axioms effective_ordered_dyson_matrix_recurrence
#print axioms effective_ordered_evolution_matrix_tsum
end
end JSP960.TrueFourCycle
