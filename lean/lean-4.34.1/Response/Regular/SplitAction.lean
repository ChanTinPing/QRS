module

public import Response.Regular.SplitCompute
@[expose] public section

open Matrix Finset
open scoped Matrix
noncomputable section
namespace Response.Regular.Split
variable {X I J K L : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq X] [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]

omit [DecidableEq I] in
theorem energy (Y : Matrix X I ℝ) (p : X → ℝ) (hp : ∀ i, 0 < p i)
    (x : I → ℝ) :
    x ⬝ᵥ (Yᴴ * (diagonal p)⁻¹ * Y) *ᵥ x = ∑ i, (Y *ᵥ x) i ^ 2 / p i := by
  have inv : (diagonal p)⁻¹ = diagonal (fun i => (p i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j <;> simp [h,(hp j).ne',Matrix.one_apply]
  rw [inv,Matrix.mul_assoc,← mulVec_mulVec,dotProduct_mulVec]
  simp only [conjTranspose_eq_transpose_of_trivial,vecMul_transpose,← mulVec_mulVec]
  unfold dotProduct
  refine sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal]
  ring

omit [DecidableEq I] in
theorem action (Y : Matrix X I ℝ) (T : Matrix K X ℝ) (p : X → ℝ) (hp : ∀ i, 0 < p i)
    (x : I → ℝ) :
    x ⬝ᵥ (kernel (diagonal p) Y T) *ᵥ x =
      (∑ i, (Y *ᵥ x) i ^ 2 / p i) - ∑ j, (T *ᵥ Y *ᵥ x) j ^ 2 / 2 := by
  have d : (1:Matrix K K ℝ) + 1 = diagonal (fun _ => 2) := by
    ext i j
    by_cases h : i = j <;> simp [h]
    norm_num
  rw [kernel,free,sub_mulVec,dotProduct_sub,d,energy Y p hp,
    energy (T*Y) _ (by intro; norm_num)]
  simp only [mulVec_mulVec]

end Response.Regular.Split
