module

public import Response.Regular.SplitMatrix
public import Response.Regular.MeshLinear
@[expose] public section

open Matrix Finset
open scoped Matrix
noncomputable section
namespace Response.Regular.Split
variable {X I J K L : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq X] [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]

def liftMat (E : (I → ℤ) ≃ₗ[ℤ] X → ℤ) : Matrix X I ℝ :=
  (LinearMap.toMatrix' E.toLinearMap).map (Int.castRingHom ℝ)

theorem unimodular (E : (I → ℤ) ≃ₗ[ℤ] X → ℤ) :
    (liftMat E * (liftMat E)ᴴ).det = 1 := by
  have size := E.finrank_eq
  simp only [Module.finrank_pi] at size
  let e := Fintype.equivOfCardEq size.symm
  let U := LinearMap.toMatrix' E.toLinearMap
  let V := LinearMap.toMatrix' E.symm.toLinearMap
  have inverse : U * V = 1 := by
    have eq : E.toLinearMap.comp E.symm.toLinearMap = LinearMap.id := by ext; simp
    rw [← LinearMap.toMatrix'_comp,eq,LinearMap.toMatrix'_id]
  have i : U.submatrix id e * V.submatrix e id = 1 := by
    rw [submatrix_mul_equiv,inverse,submatrix_id_id]
  have unit : IsUnit (U.submatrix id e).det :=
    by
      have z := (det_mul _ _).symm.trans ((congrArg Matrix.det i).trans det_one)
      exact ⟨⟨_,_,z,(mul_comm _ _).trans z⟩,rfl⟩
  have s : ((liftMat E).submatrix id e).det =
      Int.castRingHom ℝ (U.submatrix id e).det := (RingHom.map_det (Int.castRingHom ℝ) (U.submatrix id e)).symm
  have eq : ((liftMat E)ᴴ).submatrix e id = ((liftMat E).submatrix id e)ᴴ := rfl
  rw [← submatrix_id_id (liftMat E * _),submatrix_mul _ _ id e id e.bijective,
    eq,det_mul,det_conjTranspose,star_trivial,s]
  rcases Int.isUnit_iff.mp unit with h|h <;> simp [h]

end Response.Regular.Split
