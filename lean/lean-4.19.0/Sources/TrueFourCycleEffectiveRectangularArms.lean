module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section

namespace JSP960.TrueFourCycle

open scoped BigOperators

/-- Sum over two independent length ranges before taking a signed endpoint
norm. The right arm is transposed, so the orientation is unchanged. -/
theorem effective_signed_rectangular_arms
    {I J V : Type*} [Fintype V] [DecidableEq V]
    (s : Finset I) (t : Finset J)
    (A : I → Matrix V V ℝ) (B : J → Matrix V V ℝ)
    (C : Matrix V V ℝ) :
    (∑ i ∈ s, ∑ j ∈ t, A i * C * (B j).transpose) =
      (∑ i ∈ s, A i) * C * (∑ j ∈ t, B j).transpose := by
  rw [Matrix.transpose_sum]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

#print axioms effective_signed_rectangular_arms

end JSP960.TrueFourCycle
