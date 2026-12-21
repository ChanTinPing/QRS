module

public import Response.Regular.SplitShift
public import Response.Regular.SplitFrame
@[expose] public section

open Matrix Finset
open scoped Matrix
noncomputable section
namespace Response.Regular.Split
variable {X I J K L : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq X] [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]

theorem con_pos {P : Matrix X X ℝ} {D : Matrix J J ℝ} {B : Matrix J X ℝ}
    (Z : Matrix X J ℝ) (hP : P.PosDef) (hd : D.PosDef) (hz : B * Z = D) :
    (con P B).PosDef := by
  have inv : D⁻¹ * Zᴴ * Bᴴ = 1 := by
    rw [Matrix.mul_assoc,← conjTranspose_mul,hz,hd.isHermitian.eq]
    exact Matrix.nonsing_inv_mul D ((Matrix.isUnit_iff_isUnit_det D).mp hd.isUnit)
  have f : Function.Injective (Bᴴ).mulVec := by
    intro x y h
    have e := congrArg (D⁻¹ * Zᴴ).mulVec h
    simpa only [mulVec_mulVec,inv,one_mulVec] using e
  simpa only [con,conjTranspose_conjTranspose] using hP.conjTranspose_mul_mul_same f

def path (P : Matrix X X ℝ) (B : Matrix J X ℝ) (T : Matrix K X ℝ) (t : ℝ) :=
  1 - fromBlocks (-1) 0 0 (1:Matrix K K ℝ) *
    (t • (fromBlocks (con P B) (B*P*Tᴴ) (B*P*Tᴴ)ᴴ (con P T) - 1))

theorem compute (E : (I ⊕ J → ℤ) ≃ₗ[ℤ] X → ℤ)
    {P : Matrix X X ℝ} {D : Matrix J J ℝ} {B : Matrix J X ℝ} {T : Matrix K X ℝ}
    (hp : P.PosDef) (hd : D.PosDef) (hb : B = D * bottom E)
    (inv : ∀ t ∈ Set.Icc (0:ℝ) 1, (path P B T t).det ≠ 0) :
    (kernel P (left E) T).PosDef ∧
      2^Fintype.card K * (kernel P (left E) T).det * D.det^2 * P.det =
        (path P B T 1).det := by
  have a : B * left E = 0 := by rw [hb,Matrix.mul_assoc,bottom_left,Matrix.mul_zero]
  have b : B * right E = D := by rw [hb,Matrix.mul_assoc,bottom_right,Matrix.mul_one]
  have s := E.finrank_eq
  simp only [Module.finrank_pi] at s
  have ha := con_pos (right E) hp hd b
  have ht : (con P T).IsHermitian := by
    unfold con IsHermitian
    rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,
      hp.isHermitian.eq,Matrix.mul_assoc]
  have h := stability hp a s (right E) (by rw [joined,unimodular]) (inject E) ha
    (shift (B*P*Tᴴ) ha ht fun t => inv t t.2)
  rw [b] at h
  simp only [path,one_smul]
  exact h

end Response.Regular.Split
