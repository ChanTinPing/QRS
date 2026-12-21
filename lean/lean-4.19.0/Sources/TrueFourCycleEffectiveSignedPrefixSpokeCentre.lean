module

public import TrueFourCycleEffectiveDuplicateKernel
public import TrueFourCycleEffectiveSharedSpokeJacobian
public import TrueFourCycleEffectiveSharedSpokeRectangle
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def effectiveNormalizedSpokeCentre (R : ℝ→Matrix I I ℝ) (m : I→ℝ→ℝ) (z : ℝ×ℝ) :
    Matrix I I ℝ :=
  R z.1 * diagonal (fun i=>Real.exp z.1*Real.exp z.2*
    (m i (max z.1 z.2)*(1-m i (min z.1 z.2)))) * (R z.2)ᵀ

theorem effective_normalized_spoke_centre_continuous
    (R : ℝ→Matrix I I ℝ) (m : I→ℝ→ℝ) (hR : Continuous R)
    (hm : ∀ i,Continuous (m i)) : Continuous (effectiveNormalizedSpokeCentre R m) := by
  have hTranspose : Continuous (fun X : Matrix I I ℝ=>Xᵀ) :=
    continuous_pi (fun i=>continuous_pi (fun j=>(continuous_apply i).comp (continuous_apply j)))
  have hDiag : Continuous (fun z : ℝ×ℝ=> diagonal (fun i=>Real.exp z.1*Real.exp z.2*
      (m i (max z.1 z.2)*(1-m i (min z.1 z.2))))) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    by_cases hij : i=j
    · subst j
      simp only [Matrix.diagonal_apply_eq]
      exact ((Real.continuous_exp.comp continuous_fst).mul (Real.continuous_exp.comp continuous_snd)).mul
        (((hm i).comp (continuous_fst.max continuous_snd)).mul
          (continuous_const.sub ((hm i).comp (continuous_fst.min continuous_snd))))
    · simpa only [Matrix.diagonal_apply_ne _ hij] using (continuous_const :
        Continuous (fun _ : ℝ×ℝ=>(0:ℝ)))
  exact ((hR.comp continuous_fst).mul hDiag).mul (hTranspose.comp (hR.comp continuous_snd))

theorem effective_normalized_spoke_centre_marginals
    (R : ℝ→Matrix I I ℝ) (m : I→ℝ→ℝ) (z : ℝ×ℝ)
    {A B : ℝ} (hA : 0≤A) (hB : 0≤B)
    (hRow : ∀ s i,rowAbs (R s) i≤A) (hCol : ∀ s j,columnAbs (R s) j≤A)
    (hSmall : ∀ i,0 ≤ m i (max z.1 z.2)) (hMin : ∀ i,0 ≤ m i (min z.1 z.2))
    (hOne : ∀ i,m i (min z.1 z.2)≤1)
    (hExp : ∀ i,m i (max z.1 z.2)≤B*Real.exp (-(max z.1 z.2))) :
    let S := effectiveNormalizedSpokeCentre R m z
    (∀ i,rowAbs S i≤A^2*B*Real.exp (min z.1 z.2)) ∧
      ∀ j,columnAbs S j≤A^2*B*Real.exp (min z.1 z.2) := by
  let D := fun i=>Real.exp z.1*Real.exp z.2*(m i (max z.1 z.2)*(1-m i (min z.1 z.2)))
  let P := B*Real.exp (min z.1 z.2)
  have hP : 0≤P := mul_nonneg hB (Real.exp_nonneg _)
  have hD (i) : |D i|≤P := effective_heterogeneous_spoke_log_envelope (m i)
    (hSmall i) (hMin i) (hOne i) (hExp i)
  have hDr (i) : rowAbs (diagonal D) i≤P := by
    simpa [rowAbs,Matrix.diagonal_apply,abs_ite] using hD i
  have hDc (j) : columnAbs (diagonal D) j≤P := by
    simpa [columnAbs,Matrix.diagonal_apply,abs_ite,eq_comm] using hD j
  have hRr : ∀ i,rowAbs (R z.1*diagonal D) i≤A*P :=
    effective_row_budget_matrix_mul _ _ hP (hRow z.1) hDr
  have hRc : ∀ j,columnAbs (R z.1*diagonal D) j≤A*P :=
    effective_column_budget_matrix_mul _ _ hA (hCol z.1) hDc
  constructor
  · intro i
    exact (effective_row_budget_matrix_mul _ _ hA hRr
      (fun x=>hCol z.2 x) i).trans_eq (by unfold P; ring)
  · intro j
    exact (effective_column_budget_matrix_mul _ _ (mul_nonneg hA hP) hRc
      (fun x=>hRow z.2 x) j).trans_eq (by unfold P; ring)

#print axioms effective_normalized_spoke_centre_marginals
end
end JSP960.TrueFourCycle

