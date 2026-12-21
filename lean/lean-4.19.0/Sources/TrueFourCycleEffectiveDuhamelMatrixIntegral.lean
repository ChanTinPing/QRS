module

public import TrueFourCycleEffectiveSignedColumn
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Matrix
open scoped BigOperators
noncomputable section
variable {I X : Type*} [Fintype I] [MeasurableSpace X]

def effectiveEntryIntegral (μ : Measure X) (A : X → Matrix I I ℝ) : Matrix I I ℝ :=
  fun i j => ∫ x, A x i j ∂μ

theorem effective_column_entry_integral
    (μ : Measure X) (A : X → Matrix I I ℝ) (w : X→ℝ)
    (hw : Integrable w μ) (j : I) (hA : ∀ i, Integrable (fun x=>A x i j) μ)
    (hBound : ∀ᵐ x ∂μ, columnAbs (A x) j≤w x) :
    columnAbs (effectiveEntryIntegral μ A) j ≤ ∫ x, w x ∂μ := by
  unfold columnAbs effectiveEntryIntegral
  calc
    _ ≤ ∑ i, ∫ x, |A x i j| ∂μ := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun x => A x i j) (μ := μ)
    _ = ∫ x, columnAbs (A x) j ∂μ := by
      exact (integral_finset_sum Finset.univ (fun i _ => (hA i).abs)).symm
    _ ≤ _ := integral_mono_ae (integrable_finset_sum _ (fun i _ => (hA i).abs)) hw hBound

theorem effective_column_integral_three_factors
    (μ : Measure X) (F R A : X → Matrix I I ℝ) {f r : ℝ} (hf : 0≤f) (hr : 0≤r)
    (w : X→ℝ) (hw : Integrable w μ) (j : I)
    (hInt : ∀ i, Integrable (fun x=>(F x*R x*A x) i j) μ)
    (hBound : ∀ᵐ x ∂μ,
      (∀ i, columnAbs (F x) i≤f) ∧ (∀ i,columnAbs (R x) i≤r) ∧ columnAbs (A x) j≤w x) :
    columnAbs (effectiveEntryIntegral μ (fun x=>F x*R x*A x)) j ≤
      (f*r)*(∫ x,w x ∂μ) := by
  rw [←integral_const_mul]
  apply effective_column_entry_integral μ _ _ (hw.const_mul _) j hInt
  filter_upwards [hBound] with x hx
  calc
    _ ≤ (f*r)*columnAbs (A x) j :=
      columnAbs_mul_le _ _ _ (fun i => (columnAbs_mul_le _ _ _ hx.1).trans
        (mul_le_mul_of_nonneg_left (hx.2.1 i) hf))
    _ ≤ _ := mul_le_mul_of_nonneg_left hx.2.2 (mul_nonneg hf hr)

theorem effective_row_integral_three_factors
    (μ : Measure X) (A R F : X → Matrix I I ℝ) {f r : ℝ} (hf : 0≤f) (hr : 0≤r)
    (w : X→ℝ) (hw : Integrable w μ) (i : I)
    (hInt : ∀ j, Integrable (fun x=>(A x*R x*F x) i j) μ)
    (hBound : ∀ᵐ x ∂μ,
      (∀ j, rowAbs (F x) j≤f) ∧ (∀ j,rowAbs (R x) j≤r) ∧ rowAbs (A x) i≤w x) :
    rowAbs (effectiveEntryIntegral μ (fun x=>A x*R x*F x)) i ≤
      (f*r)*(∫ x,w x ∂μ) := by
  have hChart (x : X) (j k : I) :
      ((F x)ᵀ*(R x)ᵀ*(A x)ᵀ) j k = (A x*R x*F x) k j := by
    rw [←Matrix.transpose_mul, ←Matrix.transpose_mul, Matrix.mul_assoc]
    exact rfl
  have h := effective_column_integral_three_factors μ (fun x => (F x)ᵀ)
    (fun x => (R x)ᵀ) (fun x => (A x)ᵀ) hf hr w hw i
    (fun j => by simpa only [hChart] using hInt j) hBound
  simpa only [columnAbs, rowAbs, effectiveEntryIntegral, hChart] using h

#print axioms effective_row_integral_three_factors
#print axioms effective_column_integral_three_factors
end
end JSP960.TrueFourCycle
