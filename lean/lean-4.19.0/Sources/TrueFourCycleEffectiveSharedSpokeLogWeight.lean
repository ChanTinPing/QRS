module

public import TrueFourCycleEffectiveSharedSpokeOrdinaryArms
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set

/-- The two Jacobians pay one rim survival each. The central shared
spoke then cancels the larger exponential, with no division by its
survival deficit (which can vanish at time zero). -/
theorem effective_shared_spoke_log_weight (x y : ℝ) :
    Real.exp x*Real.exp y*(Real.exp (-(max x y))*(1-Real.exp (-(min x y)))) =
      Real.exp (min x y)-1 := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,min_eq_left h]
    rw [show Real.exp x*Real.exp y*(Real.exp (-y)*(1-Real.exp (-x))) =
        (Real.exp y*Real.exp (-y))*(Real.exp x-Real.exp x*Real.exp (-x)) from by ring]
    rw [←Real.exp_add,←Real.exp_add,add_neg_cancel,add_neg_cancel,Real.exp_zero,one_mul]
  · rw [max_eq_left h,min_eq_right h]
    rw [show Real.exp x*Real.exp y*(Real.exp (-x)*(1-Real.exp (-y))) =
        (Real.exp x*Real.exp (-x))*(Real.exp y-Real.exp y*Real.exp (-y)) from by ring]
    rw [←Real.exp_add,←Real.exp_add,add_neg_cancel,add_neg_cancel,Real.exp_zero,one_mul]

theorem effective_shared_spoke_log_box_bound {a b : ℝ} 
    (x y : ℝ) :
    (x,y)∈Ioc 0 a ×ˢ Ioc 0 b →
    0≤Real.exp (min x y)-1 ∧ Real.exp (min x y)-1≤Real.exp x ∧
      Real.exp (min x y)-1≤Real.exp y := by
  intro h
  have hmin : 0 ≤ min x y := le_min h.1.1.le h.2.1.le
  exact ⟨sub_nonneg.mpr (Real.one_le_exp hmin),
    (sub_le_self _ zero_le_one).trans (Real.exp_le_exp.mpr (min_le_left _ _)),
    (sub_le_self _ zero_le_one).trans (Real.exp_le_exp.mpr (min_le_right _ _))⟩

#print axioms effective_shared_spoke_log_weight
#print axioms effective_shared_spoke_log_box_bound
end JSP960.TrueFourCycle
