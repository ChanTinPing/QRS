module

public import Response.Regular.SplitUnimodular
@[expose] public section

open Matrix Finset
open scoped Matrix
noncomputable section
namespace Response.Regular.Split
variable {X I J K L : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq X] [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]

variable (E : (I ⊕ J → ℤ) ≃ₗ[ℤ] X → ℤ)

def left := (liftMat E).submatrix id Sum.inl
def right := (liftMat E).submatrix id Sum.inr
def bottom := (liftMat E.symm).submatrix Sum.inr id

omit [Fintype X] [DecidableEq X] in
theorem joined : join (left E) (right E) = liftMat E := by
  ext i j
  cases j <;> rfl

omit [DecidableEq X] [Fintype X] in
theorem lift_eq (x : I ⊕ J → ℝ) :
    liftMat E *ᵥ x = Mesh.lift E.toLinearMap x := by
  unfold liftMat Mesh.lift
  rw [Matrix.mulVecLin_apply]
  congr 5
  exact Subsingleton.elim _ _

theorem inverse : liftMat E.symm * liftMat E = 1 := by
  have e : E.symm.toLinearMap.comp E.toLinearMap = LinearMap.id := by ext; simp
  unfold liftMat
  rw [← Matrix.map_mul,← LinearMap.toMatrix'_comp,e,LinearMap.toMatrix'_id]
  simp

theorem bottom_left : bottom E * left E = 0 := by
  ext i j
  change (liftMat E.symm * liftMat E) (.inr i) (.inl j) = 0
  simp [inverse]

theorem bottom_right : bottom E * right E = 1 := by
  ext i j
  change (liftMat E.symm * liftMat E) (.inr i) (.inr j) = _
  simp [inverse,Matrix.one_apply]

theorem inject : Function.Injective (left E).mulVec := by
  let U := (liftMat E.symm).submatrix Sum.inl id
  have inv : U * left E = 1 := by
    ext i j
    change (liftMat E.symm * liftMat E) (.inl i) (.inl j) = _
    simp [inverse,Matrix.one_apply]
  intro x y h
  have e := congrArg U.mulVec h
  simpa only [mulVec_mulVec,inv,one_mulVec] using e

omit [DecidableEq X] [Fintype X] in
theorem apply_left (x : I → ℝ) :
    left E *ᵥ x = Mesh.lift E.toLinearMap (Sum.elim x 0) := by
  funext i
  rw [← lift_eq]
  simp [left,mulVec,dotProduct,Fintype.sum_sum_type]

end Response.Regular.Split
