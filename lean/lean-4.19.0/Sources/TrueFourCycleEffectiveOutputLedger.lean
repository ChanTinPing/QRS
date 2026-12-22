module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators
noncomputable section

/-- Signed sum is taken within each effective entry before this ledger.
An output may receive the signed atom from many anchors, and every anchor
atom may be sent to the three resources of its closing triangle. -/
theorem effective_output_ledger {A E : Type*} [Fintype A] [Fintype E] [DecidableEq E]
    (w : A→ℝ) (owner : A→Fin 3→E) :
    (∑ e, |∑ a,∑ c : Fin 3, if owner a c=e then w a else 0|) ≤
      3 * ∑ a, |w a| := by
  classical
  calc
    _ ≤ ∑ e,∑ a,∑ c : Fin 3, if owner a c=e then |w a| else 0 := by
      apply sum_le_sum
      intro e _
      refine (abs_sum_le_sum_abs _ _).trans ?_
      apply sum_le_sum
      intro a _
      refine (abs_sum_le_sum_abs _ _).trans ?_
      apply sum_le_sum
      intro c _
      split <;> simp_all
    _ = _ := by
      rw [sum_comm]
      conv_lhs =>
        enter [2,a]
        rw [sum_comm]
      simp [sum_ite_eq, mul_comm]
      rw [←sum_mul]; ring

/-- The tagged closing edges have at most n_anchor * h_anchor ordered
positions, which exactly cancels the flat-entry n_anchor denominator. -/
theorem effective_closing_support_cancels_flat {V : Type*} [Fintype V]
    (J : Finset (V×V)) (entry : V×V→ℝ) {N h B : ℝ}
    (hN : 0 < N) (hB : 0≤B) (hJ : (J.card:ℝ)≤N*h)
    (hE : ∀ e∈J,|entry e|≤B/N) :
    (∑ e ∈ J,|entry e|) ≤ B*h := by
  calc
    _ ≤ ∑ _e ∈ J, B/N := sum_le_sum hE
    _ = J.card • (B/N) := sum_const _
    _ ≤ (N*h)*(B/N) := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hJ (div_nonneg hB hN.le)
    _ = B*h := by field_simp

#print axioms effective_output_ledger
#print axioms effective_closing_support_cancels_flat
end
end JSP960.TrueFourCycle
