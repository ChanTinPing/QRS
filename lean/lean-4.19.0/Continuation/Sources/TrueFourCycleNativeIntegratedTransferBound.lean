module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
@[expose] public section

/-! Transfer a uniform finite-record averaged error through a
deterministic time integral and a bounded, record-dependent multiplier.
The time law may be a restriction of a probability measure. No
conditioning on the record or random-time substitution occurs. -/
namespace JSP960.TrueFourCycle
open MeasureTheory
open scoped BigOperators
noncomputable section

theorem finite_record_weighted_integral_error
    {α A B : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (S : Finset A) (Q : Finset B) (w : A→B→ℝ)
    (e k : A→B→α→ℝ) {K R : ℝ}
    (hw : ∀ a∈S,∀ b∈Q,0≤w a b)
    (hI : ∀ a∈S,∀ b∈Q,Integrable (fun x=>k a b x*e a b x) μ)
    (hK : ∀ᵐ x ∂μ,∀ a∈S,∀ b∈Q, |k a b x|≤K)
    (hR : ∀ᵐ x ∂μ, (∑ a∈S,∑ b∈Q,w a b*|e a b x|)≤R)
    (hKn : 0≤K) (hRn : 0≤R) (hμ : μ.real Set.univ≤1) :
    (∑ a∈S,∑ b∈Q,w a b*|∫ x,k a b x*e a b x ∂μ|)≤K*R := by
  have hSumI : Integrable (fun x=>∑ a∈S,∑ b∈Q,w a b*|k a b x*e a b x|) μ := by
    apply integrable_finset_sum
    intro a ha
    apply integrable_finset_sum
    intro b hb
    exact ((hI a ha b hb).abs).const_mul (w a b)
  have hCompare : ∀ᵐ x ∂μ,(∑ a∈S,∑ b∈Q,w a b*|k a b x*e a b x|)≤K*R := by
    filter_upwards [hK,hR] with x hx hRx
    calc
      _≤∑ a∈S,∑ b∈Q,w a b*(K*|e a b x|) :=
        Finset.sum_le_sum (fun a ha=>Finset.sum_le_sum (fun b hb=>by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hx a ha b hb) (abs_nonneg _)) (hw a ha b hb)))
      _=K*(∑ a∈S,∑ b∈Q,w a b*|e a b x|) := by simp only [Finset.mul_sum,mul_left_comm]
      _≤K*R := mul_le_mul_of_nonneg_left hRx hKn
  calc
    _≤∑ a∈S,∑ b∈Q,w a b*(∫ x,|k a b x*e a b x| ∂μ) :=
      Finset.sum_le_sum (fun a ha=>Finset.sum_le_sum (fun b hb=>
        mul_le_mul_of_nonneg_left (by
          simpa only [Real.norm_eq_abs] using
            (norm_integral_le_integral_norm (fun x=>k a b x*e a b x) (μ:=μ))) (hw a ha b hb)))
    _=∫ x,∑ a∈S,∑ b∈Q,w a b*|k a b x*e a b x| ∂μ := by
      rw [integral_finset_sum S (fun a ha=>integrable_finset_sum Q
        (fun b hb=>((hI a ha b hb).abs).const_mul (w a b)))]
      apply Finset.sum_congr rfl
      intro a ha
      rw [integral_finset_sum Q (fun b hb=>((hI a ha b hb).abs).const_mul (w a b))]
      apply Finset.sum_congr rfl
      intro b _
      rw [integral_const_mul]
    _≤∫ _ : α,K*R ∂μ := integral_mono_ae hSumI (integrable_const _) hCompare
    _≤K*R := by
      rw [integral_const,smul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hμ (mul_nonneg hKn hRn)).trans_eq (one_mul _)

end
end JSP960.TrueFourCycle
