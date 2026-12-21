module

public import Response.Regular.SplitExchange
@[expose] public section

open Matrix Finset
open scoped Matrix
noncomputable section
namespace Response.Regular.Split
variable {X I J K L : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq X] [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]

variable {P : Matrix X X ℝ} {Y : Matrix X I ℝ} {B : Matrix J X ℝ}
    (hP : P.PosDef) (orth : B*Y = 0)

def free (P : Matrix X X ℝ) (Y : Matrix X I ℝ) := Yᴴ*P⁻¹*Y
def con (P : Matrix X X ℝ) (B : Matrix J X ℝ) := B*P*Bᴴ

include hP orth
omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem orthogonal :
    stack (Yᴴ*P⁻¹) B * P * (stack (Yᴴ*P⁻¹) B)ᴴ =
      fromBlocks (free P Y) 0 0 (con P B) := by
  have inv := Matrix.nonsing_inv_mul P (Matrix.isUnit_iff_isUnit_det P |>.mp hP.isUnit)
  have rv := Matrix.mul_nonsing_inv P (Matrix.isUnit_iff_isUnit_det P |>.mp hP.isUnit)
  have dual : Yᴴ*Bᴴ = 0 := by rw [← conjTranspose_mul,orth,conjTranspose_zero]
  rw [stack_mul,Matrix.mul_assoc Yᴴ P⁻¹,inv,Matrix.mul_one,adj,blocks,conjTranspose_mul,
    conjTranspose_conjTranspose,hP.inv.isHermitian.eq,dual,← Matrix.mul_assoc,
    ← Matrix.mul_assoc (B*P),Matrix.mul_assoc B P,rv,Matrix.mul_one,orth]
  rfl

theorem volume (size : Fintype.card (I ⊕ J) = Fintype.card X)
    (Z : Matrix X J ℝ) (uni : (join Y Z * (join Y Z)ᴴ).det = 1)
    (hY : Function.Injective Y.mulVec) :
    (con P B).det = (free P Y).det * (B*Z).det^2 * P.det := by
  have h := gram size (stack (Yᴴ*P⁻¹) B) P (join Y Z) uni
  rw [orthogonal hP orth,blocks,orth,det_fromBlocks_zero₂₁,det_fromBlocks_zero₂₁] at h
  have u : (free P Y).det ≠ 0 := (hP.inv.conjTranspose_mul_mul_same hY).det_pos.ne'
  apply mul_left_cancel₀ u
  rw [h,free]
  ring

end Response.Regular.Split
