module

public import CriticalQueryTrueResidualForestActualOriginalDensityMoment
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

/-- Clipping to the probability argument's admissible radius does not
inflate its quadratic bill; any edit lost to clipping is charged to
four times the original squared error. The common arbitrary failure
indicator is reserved for size, row, and source shape guards. -/
theorem original_density_clip_and_failure (δ L E : ℝ) (bad : Prop)
    (hδ : 0≤δ) (hL : 0≤L) (hLE : E≤L) :
    0≤min δ (1/2) ∧ min δ (1/2)≤1/2 ∧ (min δ (1/2))^2≤δ^2 ∧
    (if bad ∨ 1/2<δ then E else 0)≤L*((if bad then 1 else 0)+4*δ^2) := by
  refine ⟨le_min hδ (by norm_num),min_le_right _ _,?_,?_⟩
  · exact pow_le_pow_left₀ (le_min hδ (by norm_num)) (min_le_left _ _) 2
  by_cases hb : bad
  · simp only [hb,true_or,ite_true]
    refine hLE.trans ?_
    calc
      L=L*1 := by ring
      _≤L*(1+4*δ^2) := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg δ]) hL
  · simp only [hb,false_or,ite_false,zero_add]
    split_ifs with h
    · refine hLE.trans ?_
      calc
        L=L*1 := by ring
        _≤L*(4*δ^2) := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (δ-1/2)]) hL
    · positivity

/-- On every weighted late-empty history, the rate mass of edits
declared bad by an original-sample guard has the original-slice
bound.  In particular no conditioning division by tape likelihood
is needed even when the edit selection depends on that tape. -/
theorem original_density_bad_rate_pointwise (δ L E : ℝ) (bad : Prop)
    (hδ : 0≤δ) (hL : 0≤L) (hLE : E≤L) :
    (if bad ∨ 1/2<δ then E else 0)≤L*((if bad then 1 else 0)+4*δ^2) :=
  (original_density_clip_and_failure δ L E bad hδ hL hLE).2.2.2

end
end JSP960.CriticalQuery.FixedSample

