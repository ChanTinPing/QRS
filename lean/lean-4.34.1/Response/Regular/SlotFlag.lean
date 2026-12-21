module

public import Response.Regular.SlotPowers
@[expose] public section

open Real Finset Matrix
open scoped Matrix Kronecker
noncomputable section
namespace Response.Regular.Slot
variable {J : Type} [Fintype J] [DecidableEq J]

structure Flag (M : Matrix J J ℝ) (x : J → ℝ) where
  rank : J → ℕ
  readout : (J → ℝ) →ₗ[ℝ] J → ℝ
  detect : ∀ v, readout v = 0 → v = 0
  next : ∀ i v, (∀ j, rank j < rank i → readout v j = 0) →
    readout (M *ᵥ v) i = x i * readout v i

variable {M : Matrix J J ℝ} {x : J → ℝ} (F : Flag M x)

def Flag.basis := LinearMap.toMatrix' F.readout

theorem Flag.basis_unit : IsUnit F.basis := by
  refine Matrix.mulVec_injective_iff_isUnit.mp ?_
  intro v w h
  rw [← sub_eq_zero]
  apply F.detect
  simpa only [basis,LinearMap.toMatrix'_mulVec,map_sub,sub_eq_zero] using h

def Flag.tri := F.basis * M * F.basis⁻¹

theorem Flag.entry (i j : J) (e : F.rank i ≤ F.rank j) :
    F.tri i j = x i * if i = j then 1 else 0 := by
  let v := F.basis⁻¹ *ᵥ Pi.single j (1:ℝ)
  have read : F.readout v = Pi.single j 1 := by
    change F.readout (F.basis⁻¹ *ᵥ Pi.single j (1:ℝ)) = _
    rw [← LinearMap.toMatrix'_mulVec F.readout]
    change F.basis *ᵥ F.basis⁻¹ *ᵥ Pi.single j (1:ℝ) = _
    rw [mulVec_mulVec,Matrix.mul_nonsing_inv F.basis
      ((Matrix.isUnit_iff_isUnit_det F.basis).mp F.basis_unit),one_mulVec]
  have z (k) (hk : F.rank k < F.rank i) : F.readout v k = 0 := by
    rw [read,Pi.single_eq_of_ne (show k ≠ j from fun t => by subst k; omega)]
  have t := F.next i v z
  rw [read,Pi.single_apply,← LinearMap.toMatrix'_mulVec F.readout] at t
  change (F.basis *ᵥ M *ᵥ F.basis⁻¹ *ᵥ Pi.single j (1:ℝ)) i = _ at t
  rw [mulVec_mulVec _ F.basis M,mulVec_mulVec,Matrix.mulVec_single_one] at t
  exact t

theorem Flag.ordered : Ordered F.rank F.tri := by
  intro i j h ne
  simp [F.entry i j h,ne]

theorem Flag.diag (i : J) : F.tri i i = x i := by simp [F.entry i i le_rfl]

end Response.Regular.Slot
