module

public import CriticalQueryTrueResidualForestChordDefectiveSum
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {W : Type*}

/-- The three costs in a clean binomial moment: relative good-witness
error, the omitted Bernoulli baseline, and actual bad-witness mass. -/
theorem forest_chord_partitioned_error (S : Finset W) (mass : W→ℝ)
    (good bad : W→Prop) (base err near : ℝ)
    (hBase : 0≤base) (hErr : 0≤err) (hNear : 0≤near)
    (hMass : ∀ w∈S,0≤mass w)
    (hGood : ∀ w∈S,good w → |mass w-base|≤err)
    (hN : ∀ w∈S,¬good w → ¬bad w → mass w≤near) :
    |(∑ w∈S,mass w)-(S.card:ℝ)*base| ≤
      (S.card:ℝ)*err + ((S.filter (fun w=>¬good w)).card:ℝ)*(base+near) +
        ∑ w∈S.filter (fun w=>¬good w ∧ bad w),mass w := by
  classical
  let X := S.filter (fun w=>¬good w)
  let Y := S.filter (fun w=>¬good w ∧ bad w)
  have hOne (w : W) (hw : w∈S) :
      |mass w-base| ≤ err+(if ¬good w then base+near else 0)+
        (if ¬good w ∧ bad w then mass w else 0) := by
    by_cases hg : good w
    · simpa [hg] using hGood w hw hg
    · have hAbs : |mass w-base|≤base+mass w := by
        apply abs_le.mpr
        constructor <;> linarith [hMass w hw]
      by_cases hb : bad w
      · simp only [hg,hb,not_false_eq_true,true_and,ite_true]
        exact hAbs.trans (by linarith)
      · simp only [hg,hb,not_false_eq_true,true_and,ite_true,ite_false,add_zero]
        exact hAbs.trans (by linarith [hN w hw hg hb])
  rw [show (S.card:ℝ)*base=∑ _w∈S,base from by simp,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hOne).trans_eq ?_)
  simp only [sum_add_distrib,sum_const,←sum_filter,nsmul_eq_mul]
  ring
end
end JSP960.CriticalQuery.FixedSample
