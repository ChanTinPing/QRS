module

public import TrueFourCycleEffectiveSignedPrefixTwoArm
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Finset
open scoped BigOperators
noncomputable section
variable {I X : Type*} [Fintype I] [MeasurableSpace X]

/-- Once the operator at each outer phase has been signed and regrouped,
outer integration and the occupied closing mask cost no extra endpoint count. -/
theorem effective_occupied_abs_integral_le (μ : Measure X) (M : Matrix I I ℝ)
    (A : X→Matrix I I ℝ) (hA : ∀ i j,Integrable (fun x=>A x i j) μ)
    (hM : ∀ i j,0≤M i j) (B : X→ℝ) (hB : Integrable B μ)
    (h : ∀ᵐ x ∂μ,effectiveOccupiedAbs M (A x)≤B x) :
    effectiveOccupiedAbs M (effectiveEntryIntegral μ A) ≤ ∫ x,B x ∂μ := by
  unfold effectiveOccupiedAbs
  calc
    _ ≤ ∑ i,∑ j,M i j*(∫ x,|A x i j| ∂μ) := by
      refine Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>?_
      apply mul_le_mul_of_nonneg_left _ (hM i j)
      simpa only [effectiveEntryIntegral,Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ:=μ) (fun x=>A x i j)
    _ = ∫ x,effectiveOccupiedAbs M (A x) ∂μ := by
      simp_rw [←MeasureTheory.integral_const_mul]
      unfold effectiveOccupiedAbs
      rw [MeasureTheory.integral_finset_sum univ]
      · apply Finset.sum_congr rfl
        intro i _
        rw [MeasureTheory.integral_finset_sum univ]
        exact fun j _=>(hA i j).abs.const_mul _
      · intro i _
        exact integrable_finset_sum _ (fun j _=>(hA i j).abs.const_mul _)
    _ ≤ _ := integral_mono_ae
      (integrable_finset_sum _ fun i _=>integrable_finset_sum _ fun j _=>(hA i j).abs.const_mul _)
      hB h

#print axioms effective_occupied_abs_integral_le
end
end JSP960.TrueFourCycle

