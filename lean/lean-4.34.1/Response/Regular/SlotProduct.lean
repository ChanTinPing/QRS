module

public import Response.Regular.SlotRankProduct
@[expose] public section

open Real Finset Matrix
open scoped Matrix Kronecker
noncomputable section
namespace Response.Regular.Slot
variable {J : Type} [Fintype J] [DecidableEq J]

theorem direct {A B : Matrix J J ℝ} (h : A*B = 0) (s : ℝ) :
    (1-s • (A+B)).det = (1-s • A).det * (1-s • B).det := by
  rw [← det_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
    Matrix.smul_mul,Matrix.mul_smul,h,smul_zero,smul_zero,sub_zero,smul_add]
  congr 1
  abel

theorem pair_factor (K W : Matrix J J ℝ)
    (U : Matrix J Unit ℝ) (V : Matrix Unit J ℝ)
    (prod : U * V = W) (uv : V * U = 1)
    (right : (K-W) * W = 0) (left : W * (K-W) = 0) (s : ℝ) :
    (1-s • (K ⊗ₖ K - W ⊗ₖ W)).det =
      (1-s • (K-W)).det ^ 2 * (1-s • ((K-W) ⊗ₖ (K-W))).det := by
  let Z := K-W
  have eq : K ⊗ₖ K - W ⊗ₖ W = (Z ⊗ₖ W + W ⊗ₖ Z) + Z ⊗ₖ Z := by
    conv_lhs => rw [show K = Z + W from (sub_add_cancel K W).symm]
    simp only [add_kronecker,kronecker_add]
    abel
  have a : (Z ⊗ₖ W + W ⊗ₖ Z) * (Z ⊗ₖ Z) = 0 := by
    rw [Matrix.add_mul,← mul_kronecker_mul,← mul_kronecker_mul]
    simp [Z,left]
  have b : (Z ⊗ₖ W) * (W ⊗ₖ Z) = 0 := by
    rw [← mul_kronecker_mul,right,zero_kronecker]
  rw [eq,direct a,direct b,← prod,right_rank U V uv,left_rank U V uv,sq,prod]

theorem reindex (M : Matrix J J ℝ) (e : Equiv.Perm J) (s : ℝ) :
    (1-s • (M.submatrix e e)).det = (1-s • M).det := by
  rw [← det_submatrix_equiv_self e (1-s • M)]
  congr 1
  ext i j
  simp [Matrix.one_apply]

end Response.Regular.Slot
