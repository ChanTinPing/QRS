module

public import Response.Regular.SplitProject
public import Response.Regular.SplitSchur
@[expose] public section

open Matrix Finset
open scoped Matrix
noncomputable section
namespace Response.Regular.Split
variable {X I J K L : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq X] [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]

def kernel (P : Matrix X X ℝ) (Y : Matrix X I ℝ) (T : Matrix K X ℝ) :=
  free P Y - (T*Y)ᴴ * ((1: Matrix K K ℝ)+1)⁻¹ * (T*Y)

def margin (P : Matrix X X ℝ) (B : Matrix J X ℝ) (T : Matrix K X ℝ) :=
  1+1-con P T + (B*P*Tᴴ)ᴴ * (con P B)⁻¹ * (B*P*Tᴴ)

def pencil (P : Matrix X X ℝ) (B : Matrix J X ℝ) (T : Matrix K X ℝ) :=
  1 - fromBlocks (-1) 0 0 (1 : Matrix K K ℝ) *
    (fromBlocks (con P B) (B*P*Tᴴ) (B*P*Tᴴ)ᴴ (con P T) - 1)

variable {P : Matrix X X ℝ} {Y : Matrix X I ℝ} {B : Matrix J X ℝ} {T : Matrix K X ℝ}

theorem reduction (hP : P.PosDef) (orth : B*Y = 0)
    (size : Fintype.card (I ⊕ J) = Fintype.card X)
    (hY : Function.Injective Y.mulVec) (hA : (con P B).PosDef)
    (hm : (margin P B T).PosDef) :
    (kernel P Y T).PosDef ∧
      2^Fintype.card K * (kernel P Y T).det = (free P Y).det * (margin P B T).det := by
  have eq : margin P B T =
      1+1-((T*Y)ᴴ)ᴴ * (free P Y)⁻¹ * (T*Y)ᴴ := by
    rw [conjTranspose_conjTranspose,conditional hP orth size hY hA T]
    unfold margin con
    abel
  have hu : (free P Y).PosDef := hP.inv.conjTranspose_mul_mul_same hY
  rw [eq] at hm
  have h := schur (T*Y)ᴴ hu double_identity hm
  rw [← eq,conjTranspose_conjTranspose,double_det] at h
  exact h

theorem stability (hP : P.PosDef) (orth : B*Y = 0)
    (size : Fintype.card (I ⊕ J) = Fintype.card X)
    (Z : Matrix X J ℝ) (uni : (join Y Z * (join Y Z)ᴴ).det = 1)
    (hY : Function.Injective Y.mulVec) (hA : (con P B).PosDef)
    (hm : (margin P B T).PosDef) :
    (kernel P Y T).PosDef ∧
      2^Fintype.card K * (kernel P Y T).det * (B*Z).det^2 * P.det = (pencil P B T).det := by
  let := hA.isUnit.invertible
  obtain ⟨stable,h⟩ := reduction hP orth size hY hA hm
  refine ⟨stable,?_⟩
  rw [h,pencil,reversal_det,volume hP orth size Z uni hY]
  unfold margin
  ring

end Response.Regular.Split
