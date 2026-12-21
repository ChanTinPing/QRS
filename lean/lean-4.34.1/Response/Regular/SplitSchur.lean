module

public import Response.Regular.SplitMatrix
@[expose] public section

open Matrix Finset
open scoped Matrix
noncomputable section
namespace Response.Regular.Split
variable {X I J K L : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq X] [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]

theorem schur {U : Matrix I I ℝ} {D : Matrix J J ℝ} (L : Matrix I J ℝ)
    (hu : U.PosDef) (hd : D.PosDef) (hk : (D - Lᴴ * U⁻¹ * L).PosDef) :
    (U - L * D⁻¹ * Lᴴ).PosDef ∧
      D.det * (U - L * D⁻¹ * Lᴴ).det = U.det * (D - Lᴴ * U⁻¹ * L).det := by
  let := hu.isUnit.invertible
  let := hd.isUnit.invertible
  have det : D.det * (U - L * D⁻¹ * Lᴴ).det = U.det * (D - Lᴴ * U⁻¹ * L).det := by
    have e := (det_fromBlocks₂₂ U L Lᴴ D).symm.trans (det_fromBlocks₁₁ U L Lᴴ D)
    simpa only [invOf_eq_nonsing_inv] using e
  have sem := (PosDef.fromBlocks₂₂ U L hd).mp ((PosDef.fromBlocks₁₁ L D hu).mpr hk.posSemidef)
  refine ⟨sem.posDef_iff_det_ne_zero.mpr ?_,det⟩
  exact right_ne_zero_of_mul (det.symm ▸ mul_ne_zero hu.det_pos.ne' hk.det_pos.ne' : D.det * (U - L * D⁻¹ * Lᴴ).det ≠ 0)

omit [Fintype J] in
theorem double_identity : ((1: Matrix J J ℝ)+1).PosDef := PosDef.one.add PosDef.one

theorem double_det : ((1: Matrix J J ℝ)+1).det = (2:ℝ)^Fintype.card J := by
  rw [show (1: Matrix J J ℝ)+1 = (2:ℝ) • (1: Matrix J J ℝ) by simp [two_smul],
    det_smul,det_one,mul_one]

end Response.Regular.Split
