module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Matrix
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Sum over all interior labels in a *fixed ordered word*, then apply
time integration. The elementary matrix identity does not assume
distinct labels; those are removed separately by the positive envelope. -/
def effectiveOrderedWalkEntry : List (Matrix V V ℝ)→V→V→ℝ
  | [],u,v => if u=v then 1 else 0
  | A::As,u,v => ∑ x,A u x*effectiveOrderedWalkEntry As x v

theorem effective_ordered_walk_entry_eq_product (As : List (Matrix V V ℝ)) (u v : V) :
    effectiveOrderedWalkEntry As u v=As.prod u v := by
  induction As generalizing u v with
  | nil => simp [effectiveOrderedWalkEntry,Matrix.one_apply]
  | cons A As ih => simp [effectiveOrderedWalkEntry,List.prod_cons,Matrix.mul_apply,ih]

theorem effective_two_arms_meeting_matrix
    (As Bs : List (Matrix V V ℝ)) (C : Matrix V V ℝ) (u v : V) :
    (∑ a,∑ b,effectiveOrderedWalkEntry As u a*C a b*effectiveOrderedWalkEntry Bs v b) =
      (As.prod*C*Bs.prod.transpose) u v := by
  simp only [effective_ordered_walk_entry_eq_product,Matrix.mul_apply,Matrix.transpose_apply]
  rw [sum_comm]
  simp_rw [sum_mul]

theorem effective_two_arms_same_vertex_matrix
    (As Bs : List (Matrix V V ℝ)) (D : V→ℝ) (u v : V) :
    (∑ a,effectiveOrderedWalkEntry As u a*D a*effectiveOrderedWalkEntry Bs v a) =
      (As.prod*diagonal D*Bs.prod.transpose) u v := by
  rw [Matrix.mul_apply]
  simp [effective_ordered_walk_entry_eq_product,Matrix.mul_diagonal]

#print axioms effective_two_arms_meeting_matrix
#print axioms effective_two_arms_same_vertex_matrix
end
end JSP960.TrueFourCycle
