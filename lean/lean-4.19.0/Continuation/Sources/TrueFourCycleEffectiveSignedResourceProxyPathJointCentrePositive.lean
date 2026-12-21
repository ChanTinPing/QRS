module

public import TrueFourCycleEffectiveSignedPrefixSpokeCentre
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset
open scoped BigOperators Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Positive joint-spoke carrier for the relative *error* only.
Unlike the signed main center, the deficit (1−m(min)) is removed.
The same two-phase marginal envelope survives that removal. -/
def effectiveProxyJointSpokeCentre (R : ℝ→Matrix I I ℝ) (m : I→ℝ→ℝ)
    (z : ℝ×ℝ) : Matrix I I ℝ :=
  R z.1*diagonal (fun i=>Real.exp z.1*Real.exp z.2*m i (max z.1 z.2))*(R z.2)ᵀ

theorem effective_proxy_joint_spoke_centre_continuous
    (R : ℝ→Matrix I I ℝ) (m : I→ℝ→ℝ) (hR : Continuous R)
    (hm : ∀ i,Continuous (m i)) :
    Continuous (effectiveProxyJointSpokeCentre R m) := by
  have hTranspose : Continuous (fun X : Matrix I I ℝ=>Xᵀ) :=
    continuous_pi (fun i=>continuous_pi (fun j=>(continuous_apply i).comp (continuous_apply j)))
  have hDiag : Continuous (fun z : ℝ×ℝ=> diagonal (fun i=>
      Real.exp z.1*Real.exp z.2*m i (max z.1 z.2))) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    by_cases hij : i=j
    · subst j
      simp only [Matrix.diagonal_apply_eq]
      exact ((Real.continuous_exp.comp continuous_fst).mul (Real.continuous_exp.comp continuous_snd)).mul
        ((hm i).comp (continuous_fst.max continuous_snd))
    · simpa only [Matrix.diagonal_apply_ne _ hij] using
        (continuous_const : Continuous (fun _ : ℝ×ℝ=>(0:ℝ)))
  exact ((hR.comp continuous_fst).mul hDiag).mul (hTranspose.comp (hR.comp continuous_snd))

theorem effective_proxy_joint_spoke_centre_marginals
    (R : ℝ→Matrix I I ℝ) (m : I→ℝ→ℝ) (z : ℝ×ℝ)
    {A B : ℝ} (hA : 0≤A) (hB : 0≤B)
    (hRow : ∀ s i,rowAbs (R s) i≤A) (hCol : ∀ s j,columnAbs (R s) j≤A)
    (hPos : ∀ i,0 ≤ m i (max z.1 z.2))
    (hExp : ∀ i,m i (max z.1 z.2)≤B*Real.exp (-(max z.1 z.2))) :
    (∀ i,rowAbs (effectiveProxyJointSpokeCentre R m z) i≤A^2*B*Real.exp (min z.1 z.2)) ∧
    ∀ j,columnAbs (effectiveProxyJointSpokeCentre R m z) j≤A^2*B*Real.exp (min z.1 z.2) := by
  let D := fun i=>Real.exp z.1*Real.exp z.2*m i (max z.1 z.2)
  let P := B*Real.exp (min z.1 z.2)
  have hP : 0≤P := mul_nonneg hB (Real.exp_nonneg _)
  have hD (i) : |D i|≤P := by
    have hDpos : 0≤D i := mul_nonneg (by positivity) (hPos i)
    rw [abs_of_nonneg hDpos]
    calc
      _ ≤ Real.exp z.1*Real.exp z.2*(B*Real.exp (-(max z.1 z.2))) :=
        mul_le_mul_of_nonneg_left (hExp i) (by positivity)
      _ = _ := by
        have h : z.1+z.2+ -(max z.1 z.2)=min z.1 z.2 := by
          rcases le_total z.1 z.2 with H|H
          · rw [max_eq_right H,min_eq_left H];ring
          · rw [max_eq_left H,min_eq_right H];ring
        unfold P
        rw [show Real.exp z.1*Real.exp z.2*(B*Real.exp (-(max z.1 z.2))) =
          B*((Real.exp z.1*Real.exp z.2)*Real.exp (-(max z.1 z.2))) by ring,
          ←Real.exp_add,←Real.exp_add,h]
  have hDr (i) : rowAbs (diagonal D) i≤P := by
    simpa [rowAbs,Matrix.diagonal_apply,abs_ite] using hD i
  have hDc (j) : columnAbs (diagonal D) j≤P := by
    simpa [columnAbs,Matrix.diagonal_apply,abs_ite,eq_comm] using hD j
  have hRr : ∀ i,rowAbs (R z.1*diagonal D) i≤A*P :=
    effective_row_budget_matrix_mul _ _ hP (hRow z.1) hDr
  have hRc : ∀ j,columnAbs (R z.1*diagonal D) j≤A*P :=
    effective_column_budget_matrix_mul _ _ hA (hCol z.1) hDc
  refine ⟨?_,?_⟩
  · intro i
    exact (effective_row_budget_matrix_mul _ _ hA hRr
      (fun x=>hCol z.2 x) i).trans_eq (by unfold P; ring)
  · intro j
    exact (effective_column_budget_matrix_mul _ _ (mul_nonneg hA hP) hRc
      (fun x=>hRow z.2 x) j).trans_eq (by unfold P; ring)

#print axioms effective_proxy_joint_spoke_centre_marginals
end
end JSP960.TrueFourCycle
