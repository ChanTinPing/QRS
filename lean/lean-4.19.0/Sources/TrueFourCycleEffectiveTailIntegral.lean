module

public import TrueFourCycleEffectiveSignedColumn
@[expose] public section

/-! Column budgets for the actual integrals of the signed long tail
after a right-hand opening. Entrywise integration happens only after
the Euclidean-to-column cancellation, so it does not reintroduce sqrt N. -/
namespace JSP960.TrueFourCycle
open MeasureTheory
open scoped BigOperators Matrix
noncomputable section

variable {I : Type*} [Fintype I]

def entryIntegralMatrix {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (K : X → Matrix I I ℝ) : Matrix I I ℝ :=
  fun i j => ∫ x, K x i j ∂μ

theorem columnAbs_entryIntegralMatrix_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (K : X → Matrix I I ℝ)
    (hInt : ∀ i j, Integrable (fun x => K x i j) μ) (j : I)
    {P : ℝ} (hP : ∀ x, columnAbs (K x) j ≤ P) :
    columnAbs (entryIntegralMatrix μ K) j ≤ P*(μ Set.univ).toReal := by
  unfold columnAbs entryIntegralMatrix
  calc
    _ ≤ ∑ i, ∫ x, |K x i j| ∂μ := by
      refine Finset.sum_le_sum fun i _ => ?_
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun x => K x i j) (μ := μ)
    _ = ∫ x, ∑ i, |K x i j| ∂μ := by
      symm
      exact integral_finset_sum _ (fun i _ => (hInt i j).abs)
    _ ≤ ∫ _ : X,P ∂μ := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _)) (integrable_const P)
      exact Filter.Eventually.of_forall hP
    _ = _ := by simp [integral_const,Measure.real,smul_eq_mul,mul_comm]

theorem signed_opened_tail_integral_column_le
    {X : Type*} [MeasurableSpace X] [DecidableEq I] [Nonempty I]
    (μ : Measure X) [IsFiniteMeasure μ] (E F : X → Matrix I I ℝ)
    (hInt : ∀ i j, Integrable (fun x => (E x*F x) i j) μ)
    {P C : ℝ} (hP : 0 ≤ P) (hC : 0 ≤ C)
    (hE : ∀ x v, vectorTwoNorm (E x *ᵥ v) ≤ P*vectorTwoNorm v)
    (hF : ∀ x i j, |F x i j| ≤ C/(Fintype.card I : ℝ))
    (j : I) :
    columnAbs (entryIntegralMatrix μ (fun x => E x*F x)) j ≤
      P*C*(μ Set.univ).toReal :=
  columnAbs_entryIntegralMatrix_le μ _ hInt j
    (fun x => signed_column_bound_from_right_mixing (E x) (F x) hC hP (hF x) (hE x) j)

theorem signed_opened_tail_integral_row_le
    {X : Type*} [MeasurableSpace X] [DecidableEq I] [Nonempty I]
    (μ : Measure X) [IsFiniteMeasure μ] (E F : X → Matrix I I ℝ)
    (hInt : ∀ i j, Integrable (fun x => (F x*E x) i j) μ)
    {P C : ℝ} (hP : 0 ≤ P) (hC : 0 ≤ C)
    (hE : ∀ x v, vectorTwoNorm ((E x)ᵀ *ᵥ v) ≤ P*vectorTwoNorm v)
    (hF : ∀ x i j, |F x i j| ≤ C/(Fintype.card I : ℝ))
    (i : I) :
    rowAbs (entryIntegralMatrix μ (fun x => F x*E x)) i ≤
      P*C*(μ Set.univ).toReal := by
  have hInt' (i j : I) : Integrable (fun x => ((E x)ᵀ*(F x)ᵀ) i j) μ := by
    simpa only [← Matrix.transpose_mul,Matrix.transpose_apply] using hInt j i
  have hResult := signed_opened_tail_integral_column_le μ (fun x => (E x)ᵀ)
    (fun x => (F x)ᵀ) hInt' hP hC hE (fun x i j => hF x j i) i
  simpa only [columnAbs,rowAbs,entryIntegralMatrix,← Matrix.transpose_mul,Matrix.transpose_apply] using hResult

end
end JSP960.TrueFourCycle

