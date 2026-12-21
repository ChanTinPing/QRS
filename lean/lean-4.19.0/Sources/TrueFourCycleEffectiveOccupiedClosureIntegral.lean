module

public import TrueFourCycleEffectiveOccupiedClosureFlat
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset MeasureTheory
open scoped BigOperators
noncomputable section
variable {I X : Type*} [Fintype I] [MeasurableSpace X]

/-- Integrate the signed, already grouped suffix at each phase. A
nonnegative closing mask is fixed outside the integral; absolute
values never enter the suffix path expansion. -/
theorem effective_occupied_flat_signed_integral (μ : Measure X)
    (M : Matrix I I ℝ) (A B : X→Matrix I I ℝ) (w : X→ℝ)
    (hM : ∀ i j,0≤M i j) (hw : Integrable w μ)
    (hAB : ∀ i j,Integrable (fun x=>(A x*B x) i j) μ)
    (hBound : ∀ᵐ x ∂μ, ∀ i j,|(A x*B x) i j|≤w x) :
    (∑ i,∑ j,M i j * |effectiveEntryIntegral μ (fun x=>A x*B x) i j|) ≤
      (∑ i,∑ j,M i j)*(∫ x,w x ∂μ) := by
  simp_rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (hM i j)
  calc
    _ ≤ ∫ x,|(A x*B x) i j| ∂μ := by
      simpa only [effectiveEntryIntegral,Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ:=μ) (fun x=>(A x*B x) i j)
    _ ≤ _ := integral_mono_ae (hAB i j).abs hw (hBound.mono (fun x h=>h i j))

theorem effective_occupied_word_against_signed_integral (μ : Measure X)
    (M : Matrix I I ℝ) (A B : X→Matrix I I ℝ) (p : X→ℝ) {d : ℝ}
    (hd : 0≤d) (hM : ∀ i j,0≤M i j) (hp : Integrable p μ)
    (hAB : ∀ i j,Integrable (fun x=>(A x*B x) i j) μ)
    (hFlat : ∀ᵐ x ∂μ, (∀ i j,|A x i j|≤d) ∧ ∀ j,columnAbs (B x) j≤p x) :
    (∑ i,∑ j,M i j * |effectiveEntryIntegral μ (fun x=>A x*B x) i j|) ≤
       (∑ i,∑ j,M i j)*d*(∫ x,p x ∂μ) := by
  have h := effective_occupied_flat_signed_integral μ M A B (fun x=>d*p x)
    hM (hp.const_mul d) hAB
    (hFlat.mono (fun x hx i j=>effective_product_flat_entry_col (A x) (B x) hd hx.1 hx.2 i j))
  rw [integral_const_mul] at h
  simpa only [mul_assoc] using h

#print axioms effective_occupied_word_against_signed_integral
end
end JSP960.TrueFourCycle
