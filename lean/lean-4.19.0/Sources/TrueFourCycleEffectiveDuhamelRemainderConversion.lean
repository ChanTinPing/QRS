module

public import TrueFourCycleEffectiveDuhamelOrdinaryStep
public import TrueFourCycleEffectiveOperatorEvolution
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem effective_operator_matrix_inverse (T : EffectiveEucEnd I) :
    effectiveMatrixCLM (effectiveOperatorMatrix T) = T := by
  have h : effectiveOperatorMatrix T = (effectiveMatrixCLM (I:=I)).symm T := by
    rw [←(effectiveMatrixCLM (I:=I)).apply_symm_apply T, effective_operator_matrix_clm]
    simp only [StarAlgEquiv.symm_apply_apply]
  rw [h,StarAlgEquiv.apply_symm_apply]

theorem effective_operator_matrix_adjoint (T : EffectiveEucEnd I) :
    effectiveOperatorMatrix (star T) = (effectiveOperatorMatrix T)ᵀ := by
  apply (effectiveMatrixCLM (I:=I)).injective
  change effectiveMatrixCLM (effectiveOperatorMatrix (star T)) =
    effectiveMatrixCLM ((effectiveOperatorMatrix T)ᵀ)
  rw [effective_operator_matrix_inverse]
  have h (A : Matrix I I ℝ) : star A=Aᵀ := by
    ext i j
    simp [Matrix.star_apply]
  rw [←h, map_star, effective_operator_matrix_inverse]

theorem effective_operator_matrix_column_spectral (T : EffectiveEucEnd I) (j : I) :
    columnAbs (effectiveOperatorMatrix T) j ≤
      Real.sqrt (Fintype.card I : ℝ)*‖T‖ := by
  let v := T (EuclideanSpace.single j 1)
  have hh : ‖v‖≤‖T‖ := by
    simpa [v] using T.le_opNorm (EuclideanSpace.single j (1:ℝ))
  have hA := vectorAbsSum_le_cardSqrt_twoNorm (fun i=>v i)
  have hn : vectorTwoNorm (fun i=>v i)=‖v‖ := by
    rw [EuclideanSpace.norm_eq]
    simp only [vectorTwoNorm,Real.norm_eq_abs,sq_abs]
  rw [hn] at hA
  exact hA.trans (mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _))

theorem effective_operator_matrix_two_marginal_spectral (T : EffectiveEucEnd I) :
    effectiveTwoMarginals T (Real.sqrt (Fintype.card I : ℝ)*‖T‖) := by
  refine ⟨fun i=>?_ ,effective_operator_matrix_column_spectral T⟩
  have h := effective_operator_matrix_column_spectral (star T) i
  rw [effective_operator_matrix_adjoint,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint.norm_map] at h
  exact h

#print axioms effective_operator_matrix_two_marginal_spectral
end
end JSP960.TrueFourCycle
