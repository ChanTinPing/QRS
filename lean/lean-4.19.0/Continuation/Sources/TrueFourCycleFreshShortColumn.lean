module

public import TrueFourCycleEffectiveLinkMixing
public import BookJointSurvivalOperator
@[expose] public section

namespace JSP960.TrueFourCycle
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I]

/-- Test a real matrix row against its coordinate signs, then reflect
it. This uses an infinity vector bound, not a Euclidean norm bound. -/
theorem off_fresh_short_column_from_symmetric_action (A : Matrix I I ℝ)
    (L : ℝ) (hSym : ∀ i j, A i j = A j i)
    (hAction : ∀ (v : I → ℝ), (∀ j, |v j| ≤ 1) →
      ∀ i, |∑ j, A i j * v j| ≤ L) (i : I) :
    columnAbs A i ≤ L := by
  let v (j : I) : ℝ := if 0 ≤ A i j then 1 else -1
  have hv (j : I) : |v j| ≤ 1 := by
    unfold v
    split <;> norm_num
  have hw := hAction v hv i
  have hs : (∑ j, A i j * v j) = columnAbs A i := by
    unfold columnAbs
    apply Finset.sum_congr rfl
    intro j _
    rw [hSym j i]
    by_cases h : 0 ≤ A i j
    · simp [v, h, abs_of_nonneg h]
    · simp [v, h, abs_of_neg (lt_of_not_ge h)]
  rw [hs] at hw
  exact (le_abs_self _).trans hw

/-- The infinity CLM used by the wheel estimate acts by its literal
basis matrix, so the column estimate has no dimension factor. -/
theorem off_fresh_short_column_from_clm [DecidableEq I]
    (L : (I → ℝ) →L[ℝ] (I → ℝ)) (P : ℝ) (hNorm : ‖L‖ ≤ P)
    (hSym : ∀ i j, L (Pi.single j 1) i = L (Pi.single i 1) j) (i : I) :
    columnAbs (fun i j => L (Pi.single j 1) i) i ≤ P := by
  apply off_fresh_short_column_from_symmetric_action _ P hSym _ i
  intro v hv j
  have hNormV : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg (by norm_num)).2
    (fun a => by simpa only [Real.norm_eq_abs] using hv a)
  have hvSum : (∑ a, v a • (Pi.single a 1 : I → ℝ)) = v := by
    ext a
    simp [Finset.sum_apply,Pi.single_apply,Pi.smul_apply,smul_eq_mul]
  have hEval : (∑ a, L (Pi.single a 1) j * v a) = L v j := by
    conv_rhs => rw [←hvSum]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [hEval, ←Real.norm_eq_abs]
  exact (norm_le_pi_norm (L v) j).trans <|
    (L.le_opNorm v).trans (by nlinarith [norm_nonneg L, norm_nonneg v])

end
end JSP960.TrueFourCycle
