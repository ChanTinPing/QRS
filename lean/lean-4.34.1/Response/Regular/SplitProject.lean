module

public import Response.Regular.SplitVolume
@[expose] public section

open Matrix Finset
open scoped Matrix
noncomputable section
namespace Response.Regular.Split
variable {X I J K L : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq X] [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]

variable {P : Matrix X X ℝ} {Y : Matrix X I ℝ} {B : Matrix J X ℝ}
    (hP : P.PosDef) (orth : B*Y = 0)
    (size : Fintype.card (I ⊕ J) = Fintype.card X)
    (hY : Function.Injective Y.mulVec) (hA : (con P B).PosDef)

include hP orth size hY hA

theorem project :
    P = Y*(free P Y)⁻¹*Yᴴ + P*Bᴴ*(con P B)⁻¹*B*P := by
  let W := stack (Yᴴ*P⁻¹) B
  let U := free P Y
  let A := con P B
  have act : W * P * Wᴴ = fromBlocks U 0 0 A := orthogonal hP orth
  have hU : U.PosDef := hP.inv.conjTranspose_mul_mul_same hY
  let R := fromBlocks U⁻¹ 0 0 A⁻¹
  have hr : W * (P*Wᴴ*R) = 1 := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,act]
    unfold R
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,
      Matrix.mul_nonsing_inv U ((Matrix.isUnit_iff_isUnit_det U).mp hU.isUnit),
      Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),fromBlocks_one]
  have hl := (Matrix.mul_eq_one_comm_of_card_eq _ _ _ size).mp hr
  have st : W * P = stack Yᴴ (B*P) := by
    unfold W
    rw [stack_mul,Matrix.mul_assoc Yᴴ P⁻¹,Matrix.nonsing_inv_mul P
      ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit),Matrix.mul_one]
  have dual : P*Wᴴ = join Y (P*Bᴴ) := by
    have e := congrArg Matrix.conjTranspose st
    rwa [conjTranspose_mul,hP.isHermitian.eq,adj Yᴴ (B*P),conjTranspose_conjTranspose,
      conjTranspose_mul,hP.isHermitian.eq] at e
  conv_lhs => rw [← Matrix.one_mul P,← hl]
  rw [Matrix.mul_assoc,st,dual,Matrix.mul_assoc,scale,multiply]
  simp only [Matrix.mul_assoc,U,A]

omit [Fintype K] [DecidableEq K] in
theorem conditional (T : Matrix K X ℝ) :
    (T*Y)*(free P Y)⁻¹*(T*Y)ᴴ =
      T*P*Tᴴ - (B*P*Tᴴ)ᴴ*(con P B)⁻¹*(B*P*Tᴴ) := by
  apply eq_sub_iff_add_eq.mpr
  conv_rhs => rw [project hP orth size hY hA]
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,hP.isHermitian.eq,
    Matrix.mul_add, Matrix.add_mul,Matrix.mul_assoc]

end Response.Regular.Split
