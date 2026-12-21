module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Response.Regular.SlotLimit
@[expose] public section

open Real Finset Matrix
open scoped Matrix Kronecker
noncomputable section
namespace Response.Regular.Slot
variable {J : Type} [Fintype J] [DecidableEq J]

theorem right_rank (U : Matrix J Unit ℝ) (V : Matrix Unit J ℝ) (uv : V*U = 1)
    (Q : Matrix J J ℝ) (s : ℝ) :
    (1-s • (Q ⊗ₖ (U*V))).det = (1-s • Q).det := by
  have t : Q ⊗ₖ (U*V) = (Q ⊗ₖ U) * ((1:Matrix J J ℝ) ⊗ₖ V) := by
    rw [← mul_kronecker_mul,Matrix.mul_one]
  rw [t,← Matrix.smul_mul,det_one_sub_mul_comm,Matrix.mul_smul,← mul_kronecker_mul,
    Matrix.one_mul,uv]
  have e : (1-s • (Q ⊗ₖ (1 : Matrix Unit Unit ℝ))) = (1-s • Q) ⊗ₖ (1 : Matrix Unit Unit ℝ) := by
    ext ⟨i,x⟩ ⟨j,y⟩
    simp [Matrix.one_apply]
  rw [e,det_kronecker]
  simp

theorem left_rank (U : Matrix J Unit ℝ) (V : Matrix Unit J ℝ) (uv : V*U = 1)
    (Q : Matrix J J ℝ) (s : ℝ) :
    (1-s • ((U*V) ⊗ₖ Q)).det = (1-s • Q).det := by
  have t : (U*V) ⊗ₖ Q = (U ⊗ₖ Q) * (V ⊗ₖ (1:Matrix J J ℝ)) := by
    rw [← mul_kronecker_mul,Matrix.mul_one]
  rw [t,← Matrix.smul_mul,det_one_sub_mul_comm,Matrix.mul_smul,← mul_kronecker_mul,
    Matrix.one_mul,uv]
  have e : (1-s • ((1 : Matrix Unit Unit ℝ) ⊗ₖ Q)) = (1 : Matrix Unit Unit ℝ) ⊗ₖ (1-s • Q) := by
    ext ⟨x,i⟩ ⟨y,j⟩
    simp [Matrix.one_apply]
  rw [e,det_kronecker]
  simp

end Response.Regular.Slot
