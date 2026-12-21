module

public import Response.Regular.PivotIntegral
@[expose] public section

open Matrix Finset
open scoped Classical
noncomputable section
namespace Response.Regular.Mesh
variable {X J K : Type} [Fintype X] [Fintype J]

def lift (f : (X → ℤ) →ₗ[ℤ] J → ℤ) : (X → ℝ) →ₗ[ℝ] J → ℝ :=
  (LinearMap.toMatrix' f |>.map (Int.castRingHom ℝ)).mulVecLin

omit [Fintype J] in
theorem formula (f : (X → ℤ) →ₗ[ℤ] J → ℤ) (x : X → ℝ) (i : J) :
    lift f x i = ∑ j, (f (Pi.single j 1) i:ℝ) * x j := by
  simp [lift,mulVec,dotProduct,LinearMap.toMatrix'_apply]

omit [Fintype J] in
theorem integer (f : (X → ℤ) →ₗ[ℤ] J → ℤ) (x : X → ℤ) :
    lift f (fun i => (x i:ℝ)) = fun i => (f x i:ℝ) := by
  funext i
  rw [← LinearMap.toMatrix'_mulVec f x]
  simp [lift,mulVec,dotProduct]

theorem compose (f : (J → ℤ) →ₗ[ℤ] K → ℤ) (g : (X → ℤ) →ₗ[ℤ] J → ℤ)
    (x : X → ℝ) : lift f (lift g x) = lift (f.comp g) x := by
  simp only [lift,mulVecLin_apply,mulVec_mulVec,LinearMap.toMatrix'_comp,Matrix.map_mul]

theorem identity (x : X → ℝ) : lift (LinearMap.id : (X → ℤ) →ₗ[ℤ] X → ℤ) x = x := by
  funext i
  simp [formula,Pi.single_apply,ite_mul]

theorem cancel (E : (X → ℤ) ≃ₗ[ℤ] J → ℤ) (x : X → ℝ) :
    lift E.symm.toLinearMap (lift E.toLinearMap x) = x := by
  have t : E.symm.toLinearMap.comp E.toLinearMap = LinearMap.id := by ext; simp
  rw [compose,t,identity]

omit [Fintype J] in
theorem cont (f : (X → ℤ) →ₗ[ℤ] J → ℤ) : Continuous (lift f) :=
  (lift f).continuous_of_finiteDimensional

end Response.Regular.Mesh
