module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators

/-- A doubled overlap with k shared positions in independent tapes costs
x^k/(k!)²; summing all allowed positive sizes is uniformly O(x). -/
theorem effective_overlap_geometric {x : ℝ} (hx : 0 ≤ x) (hhalf : x ≤ 1/2) (M : ℕ) :
    (∑ k ∈ range M, x^(k+1)/((k+1).factorial:ℝ)^2) ≤ 2*x := by
  have hGeom (m : ℕ) : (∑ k ∈ range m, x^(k+1)) ≤ 2*x := by
    induction m with
    | zero => simpa using (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hx)
    | succ m ih =>
      have hId (j : ℕ) : (∑ k ∈ range (j+1), x^(k+1)) =
          x + x * (∑ k ∈ range j, x^(k+1)) := by
        rw [Finset.sum_range_succ', Finset.mul_sum]
        simp [pow_add,mul_comm,add_comm]
      rw [hId]
      nlinarith [mul_le_mul_of_nonneg_left ih hx, mul_le_mul_of_nonneg_left hhalf hx]
  refine (sum_le_sum fun k _ => ?_).trans (hGeom M)
  apply div_le_self (pow_nonneg hx _)
  have hF : (1:ℝ) ≤ ((k+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (k+1)
  nlinarith

#print axioms effective_overlap_geometric
end JSP960.TrueFourCycle
