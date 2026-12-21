module

public import Response.Regular.PivotBalance
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.FreeModule.PID
@[expose] public section

open Finset
noncomputable section
namespace Response.Regular.Pivot

variable {X J : Type} [Fintype X] [Fintype J]

theorem coordinates (L : (X → ℤ) →ₗ[ℤ] (J → ℤ)) (surj : Function.Surjective L) :
    ∃ r : ℕ, ∃ E : ((Fin r → ℤ) × (J → ℤ)) ≃ₗ[ℤ] (X → ℤ), ∀ v, L (E v) = v.2 := by
  obtain ⟨G,h⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
  have e (y : J → ℤ) : L (G y) = y := LinearMap.congr_fun h y
  letI : Module.Free ℤ (LinearMap.ker L) := Module.free_of_finite_type_torsion_free'
  let r := Module.finrank ℤ (LinearMap.ker L)
  let B : (Fin r → ℤ) ≃ₗ[ℤ] LinearMap.ker L := (Module.finBasis ℤ (LinearMap.ker L)).equivFun.symm
  let F : ((Fin r → ℤ) × (J → ℤ)) →ₗ[ℤ] (X → ℤ) :=
    ((LinearMap.ker L).subtype.comp B.toLinearMap).coprod G
  have formula (v) : F v = (B v.1).val + G v.2 := rfl
  have good (v) : L (F v) = v.2 := by
    rw [formula,map_add,e,show L (B v.1).val = 0 from (B v.1).property,zero_add]
  have bij : Function.Bijective F := by
    constructor
    · intro a b eq
      have u := congrArg L eq
      rw [good,good] at u
      rw [formula,formula,u] at eq
      exact Prod.ext (B.injective (Subtype.ext (add_right_cancel eq))) u
    · intro x
      let z : LinearMap.ker L := ⟨x - G (L x),by rw [LinearMap.mem_ker,map_sub,e,sub_self]⟩
      refine ⟨(B.symm z,L x),?_⟩
      rw [formula]
      simp [z]
  exact ⟨r,LinearEquiv.ofBijective F bij,good⟩

end Response.Regular.Pivot
