module

public import TrueFourCycleEffectiveDuhamelMatrixIntegral
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Matrix
open scoped BigOperators
noncomputable section
variable {I X : Type*} [Fintype I] [MeasurableSpace X]

def effectiveEntryAbsSum (A : Matrix I I ℝ) : ℝ := ∑ i, rowAbs A i

theorem effective_abs_sum_as_columns (A : Matrix I I ℝ) :
    effectiveEntryAbsSum A=∑ j,columnAbs A j := by
  unfold effectiveEntryAbsSum rowAbs columnAbs
  exact Finset.sum_comm

theorem effective_anchor_entry_sum_product (A C B : Matrix I I ℝ) {p q : ℝ}
    (hp : 0≤p) (hA : ∀ i, columnAbs A i≤p)
    (hB : ∀ j, rowAbs B j≤q) :
    effectiveEntryAbsSum (A*C*B)≤(p*q)*effectiveEntryAbsSum C := by
  have hLeft : ∀ D : Matrix I I ℝ, effectiveEntryAbsSum (A*D)≤p*effectiveEntryAbsSum D := by
    intro D
    simp_rw [effective_abs_sum_as_columns, Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _=> columnAbs_mul_le A D j hA)
  have hRight : effectiveEntryAbsSum (C*B)≤q*effectiveEntryAbsSum C := by
    unfold effectiveEntryAbsSum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h := columnAbs_mul_le Bᵀ Cᵀ i hB
    rw [←Matrix.transpose_mul] at h
    exact h
  rw [Matrix.mul_assoc]
  exact (hLeft _).trans ((mul_le_mul_of_nonneg_left hRight hp).trans_eq (by ring))

/-- Equal-time central source, integrated before taking the total entry
norm. This costs neither a factor of the number of anchor vertices nor
a new norm conversion beyond the two input arm budgets. -/
theorem effective_anchor_entry_sum_integral (μ : Measure X) (A C B : X→Matrix I I ℝ)
    (w : X→ℝ) (hw : Integrable w μ)
    {p q : ℝ} (hp : 0≤p) (hq : 0≤q)
    (hInt : ∀ i j, Integrable (fun x=>(A x*C x*B x) i j) μ)
    (hBound : ∀ᵐ x ∂μ,
      (∀ i,columnAbs (A x) i≤p) ∧ (∀ j,rowAbs (B x) j≤q) ∧
      effectiveEntryAbsSum (C x)≤w x) :
    effectiveEntryAbsSum (effectiveEntryIntegral μ (fun x=>A x*C x*B x)) ≤
      (p*q)*(∫ x,w x ∂μ) := by
  let F := fun x=>A x*C x*B x
  have hcol (j : I) : Integrable (fun x=>columnAbs (F x) j) μ :=
    integrable_finset_sum _ (fun i _ => (hInt i j).abs)
  rw [effective_abs_sum_as_columns]
  calc
    _ ≤ ∑ j,∫ x,columnAbs (F x) j ∂μ :=
      Finset.sum_le_sum (fun j _=> effective_column_entry_integral μ F _ (hcol j) j
        (fun i=>hInt i j) (Filter.Eventually.of_forall (fun _=>le_rfl)))
    _ = ∫ x,effectiveEntryAbsSum (F x) ∂μ := by
      simp_rw [effective_abs_sum_as_columns]
      exact (integral_finset_sum Finset.univ (fun j _=>hcol j)).symm
    _ ≤ ∫ x,(p*q)*w x ∂μ := by
      refine integral_mono_ae ?_ (hw.const_mul _) ?_
      · simp_rw [effective_abs_sum_as_columns]
        exact integrable_finset_sum _ (fun j _=>hcol j)
      · filter_upwards [hBound] with x hx
        exact (effective_anchor_entry_sum_product _ _ _ hp hx.1 hx.2.1).trans
          (mul_le_mul_of_nonneg_left hx.2.2 (mul_nonneg hp hq))
    _ = _ := integral_const_mul _ _

#print axioms effective_anchor_entry_sum_integral
end
end JSP960.TrueFourCycle
