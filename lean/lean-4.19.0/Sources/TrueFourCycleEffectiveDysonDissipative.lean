module

public import TrueFourCycleEffectiveOperatorEvolution
public import TrueFourCycleEffectiveDysonSolution
@[expose] public section

namespace JSP960.TrueFourCycle
open scoped RealInnerProductSpace
noncomputable section
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The actual signed ordered series, not an assumed solution, enjoys
the dissipative bound in both multiplication orientations. -/
theorem effective_ordered_evolution_dissipative
    (right : Bool) (P : EffectiveEnd F) (R : ℝ→EffectiveEnd F)
    {a b C δ : ℝ} (hab : a≤b) (hC : 0≤C)
    (hCont : Continuous R) (hNorm : ∀ t, ‖P+R t‖≤C)
    (hP : ∀ y : F, (0:ℝ) ≤ inner ℝ y (P y))
    (hR : ∀ t∈Set.Icc a b, ‖R t‖≤δ) :
    ‖effectiveOrderedEvolution right a (fun t=>P+R t) b‖ ≤
      Real.exp (δ*(b-a)) := by
  let W := fun t => P+R t
  let E := effectiveOrderedEvolution right a W
  have hDeriv (t : ℝ) :
      HasDerivAt E (if right then -(E t*W t) else -(W t*E t)) t :=
    effective_ordered_evolution_deriv right a W (continuous_const.add hCont) hC hNorm t
  have hA : E a=1 := effective_ordered_evolution_at_start right a W
  cases right
  · exact effective_left_operator_evolution_bound E P R hab hA hP hR
      (fun t _=>by simpa only [Bool.false_eq_true,ite_false,W] using hDeriv t)
  · exact effective_right_operator_evolution_bound E P R hab hA hP hR
      (fun t _=>by simpa only [ite_true,W] using hDeriv t)

#print axioms effective_ordered_evolution_dissipative
end
end JSP960.TrueFourCycle
