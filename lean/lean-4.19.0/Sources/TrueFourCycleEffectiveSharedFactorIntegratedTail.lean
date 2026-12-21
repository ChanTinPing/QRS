module

public import TrueFourCycleEffectiveSharedFactorCoupledTail
public import TrueFourCycleEffectiveSharedMarkIntegratedLimit
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset MeasureTheory
open scoped BigOperators
noncomputable section

theorem effective_shared_factor_integrated_coupled_tail {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {K : ℕ} (hK : 2≤K)
    (f : (ℕ×ℕ)→X→ℝ) {a b C : ℝ} (ha : 0≤a) (hb : 0≤b) (hC : 0≤C)
    (hInt : ∀ p∈(range K) ×ˢ (range K), Integrable (f p) μ)
    (hF : ∀ᵐ z ∂μ, ∀ p∈(range K) ×ˢ (range K),
      |f p z|≤C*effectiveFactorialLengthWeight a b p) :
    |(∫ z,∑ p∈(range K) ×ˢ (range K),f p z ∂μ) -
      (∫ z,∑ p∈effectiveSharedLengthIndex K,f p z ∂μ)| ≤
      C*Real.exp (2*(a+b))/(2:ℝ)^(K-1) := by
  have hRect := integrable_finset_sum _ hInt
  have hTri : Integrable (fun z=>∑ p∈effectiveSharedLengthIndex K,f p z) μ := by
    apply integrable_finset_sum
    intro p hp
    exact hInt p ((mem_filter.mp hp).1)
  rw [←integral_sub hRect hTri]
  calc
    _ ≤ ∫ z, |(∑ p∈(range K) ×ˢ (range K),f p z) -
      (∑ p∈effectiveSharedLengthIndex K,f p z)| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=μ)
        (fun z=>(∑ p∈(range K) ×ˢ (range K),f p z)-(∑ p∈effectiveSharedLengthIndex K,f p z))
    _ ≤ ∫ _ : X,C*Real.exp (2*(a+b))/(2:ℝ)^(K-1) ∂μ := by
      apply integral_mono_ae (hRect.sub hTri).abs (integrable_const _)
      filter_upwards [hF] with z hz
      exact effective_shared_factor_coupled_tail_scaled K hK (fun p=>f p z) ha hb hC hz
    _ = _ := by simp

#print axioms effective_shared_factor_integrated_coupled_tail
end
end JSP960.TrueFourCycle
