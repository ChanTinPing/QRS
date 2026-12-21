module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Basic.Real.Basic
@[expose] public section

open Matrix
namespace Response.Regular
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Marked Pairings (9), without requiring an invertible full star covariance.
The first block consists of antisymmetric differences. -/
theorem schur_factor (A : Matrix I I ℝ) (B : Matrix I J ℝ) (C : Matrix J I ℝ)
    (D R : Matrix J J ℝ) [Invertible A] [Invertible (1+R)] :
    (1 - fromBlocks (-1) 0 0 R * (fromBlocks A B C D - 1)).det =
      A.det * (1+R).det * (1 - (D - C * A⁻¹ * B) * (1-(1+R)⁻¹)).det := by
  rw [det_one_sub_mul_comm, sub_mul, one_mul,
    show (1 : Matrix (I ⊕ J) (I ⊕ J) ℝ) = fromBlocks 1 0 0 1 from fromBlocks_one.symm]
  rw [fromBlocks_multiply]
  simp only [sub_eq_add_neg,neg_add_rev,fromBlocks_neg,fromBlocks_add,
    mul_neg,Matrix.mul_one,Matrix.mul_zero,zero_add,add_zero,neg_neg,neg_zero,add_neg_cancel_left]
  have fact : (1 - (D - C * A⁻¹ * B) * (1-(1+R)⁻¹)) * (1+R) =
      1 + R - D*R + C*A⁻¹*(B*R) := by
    rw [sub_mul, Matrix.one_mul, Matrix.mul_assoc, sub_mul (1 : Matrix J J ℝ) _ (1+R), Matrix.one_mul,
      inv_mul_of_invertible]
    noncomm_ring
    rw [Matrix.mul_assoc (C*A⁻¹) B R]
  have eq := congrArg Matrix.det fact
  rw [Matrix.det_mul] at eq
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  simp only [Matrix.mul_neg,sub_neg_eq_add, neg_neg, Matrix.mul_one]
  rw [show 1 + (R + -(D*R)) = 1 + R - D*R by noncomm_ring, ← eq]
  simp only [← sub_eq_add_neg]
  ac_rfl

end Response.Regular
