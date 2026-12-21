module

public import TrueFourCycleEffectiveSignedColumn
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

def effectiveFlatMatrix (t b : ℝ) : Matrix I I ℝ :=
  1 + (Real.exp (t-b)-1) • flatLinkMatrix

theorem effective_flat_matrix_entry_bound {t b : ℝ} (htb : t≤b) (i j : I) :
    |(effectiveFlatMatrix t b : Matrix I I ℝ) i j|
      ≤ (if i=j then 1 else 0)+(Fintype.card I : ℝ)⁻¹ := by
  have hβ : Real.exp (t-b) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (sub_nonpos.mpr htb)
  have hβ' : |Real.exp (t-b)-1|≤1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hβ)]
    linarith [Real.exp_pos (t-b)]
  simp only [effectiveFlatMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, flatLinkMatrix,
    smul_eq_mul]
  exact (abs_add_le _ _).trans (by
    simp only [abs_mul, abs_of_nonneg (inv_nonneg.mpr (by positivity : (0:ℝ)≤Fintype.card I))]
    split_ifs <;> norm_num <;> linarith [mul_le_mul_of_nonneg_right hβ'
      (by positivity : (0:ℝ)≤(Fintype.card I : ℝ)⁻¹)])

theorem effective_flat_matrix_row_bound {t b : ℝ} (htb : t≤b) (i : I) :
    rowAbs (effectiveFlatMatrix t b : Matrix I I ℝ) i ≤ 2 := by
  unfold rowAbs
  refine (Finset.sum_le_sum (fun j _ => effective_flat_matrix_entry_bound htb i j)).trans_eq ?_
  rw [Finset.sum_add_distrib]
  have hN : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [hN, Finset.sum_ite_eq]; norm_num

theorem effective_flat_matrix_column_bound {t b : ℝ} (htb : t≤b) (j : I) :
    columnAbs (effectiveFlatMatrix t b : Matrix I I ℝ) j ≤ 2 := by
  have hSym (i j : I) : (effectiveFlatMatrix t b : Matrix I I ℝ) i j =
      (effectiveFlatMatrix t b : Matrix I I ℝ) j i := by
    simp [effectiveFlatMatrix, Matrix.one_apply, flatLinkMatrix, eq_comm]
  simpa only [columnAbs, rowAbs, hSym] using
    (effective_flat_matrix_row_bound htb j)

#print axioms effective_flat_matrix_row_bound
#print axioms effective_flat_matrix_column_bound
end
end JSP960.TrueFourCycle
