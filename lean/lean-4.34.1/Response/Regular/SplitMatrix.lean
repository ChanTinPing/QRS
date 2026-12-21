module

public import Response.Regular.Positive
@[expose] public section

open Matrix Finset
open scoped Matrix
noncomputable section
namespace Response.Regular.Split
variable {X I J K L : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq X] [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]

def stack (U : Matrix I X ℝ) (V : Matrix J X ℝ) : Matrix (I ⊕ J) X ℝ :=
  of (Sum.elim U V)

def join (U : Matrix X I ℝ) (V : Matrix X J ℝ) : Matrix X (I ⊕ J) ℝ :=
  of fun i => Sum.elim (U i) (V i)

omit [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [DecidableEq X] [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L] in
theorem blocks (U : Matrix I X ℝ) (V : Matrix J X ℝ) (Y : Matrix X K ℝ) (Z : Matrix X L ℝ) :
    stack U V * join Y Z = fromBlocks (U*Y) (U*Z) (V*Y) (V*Z) := by
  ext i j
  cases i <;> cases j <;> rfl

omit [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq X] [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem stack_mul (U : Matrix I X ℝ) (V : Matrix J X ℝ) (P : Matrix X K ℝ) :
    stack U V * P = stack (U*P) (V*P) := by
  ext i j
  cases i <;> rfl

omit [Fintype I] [Fintype J] [Fintype X] [DecidableEq X] [DecidableEq I] [DecidableEq J] in
theorem adj (U : Matrix I X ℝ) (V : Matrix J X ℝ) :
    (stack U V)ᴴ = join Uᴴ Vᴴ := by
  ext i j
  cases j <;> rfl

omit [Fintype X] [Fintype K] [DecidableEq X] [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem multiply (Y : Matrix X I ℝ) (Z : Matrix X J ℝ) (U : Matrix I K ℝ) (V : Matrix J K ℝ) :
    join Y Z * stack U V = Y*U + Z*V := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  rfl

omit [Fintype X] [DecidableEq X] [DecidableEq I] [DecidableEq J] in
theorem scale (A : Matrix I I ℝ) (D : Matrix J J ℝ) (U : Matrix I X ℝ) (V : Matrix J X ℝ) :
    fromBlocks A 0 0 D * stack U V = stack (A*U) (D*V) := by
  ext i j
  cases i <;> simp [Matrix.mul_apply,Fintype.sum_sum_type,stack] <;> rfl

end Response.Regular.Split
