module

public import TrueFourCycleEffectiveCoupledLimitGeneric
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset Set MeasureTheory
open scoped Topology BigOperators
noncomputable section

/-- Pass the rectangular signed limit through the actual restricted
phase measure. The measure need not have total mass one. A uniform
factorial majorant pays domination while every signed sum stays inside. -/
theorem effective_proxy_phase_rectangle_integral_limit
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : (ℕ×ℕ)→X→ℝ) (g : X→ℝ)
    {U V C : ℝ} (hU : 0≤U) (hV : 0≤V) (hC : 0≤C)
    (hMeas : ∀ p,Measurable (f p))
    (hBound : ∀ᵐ z ∂μ,∀ p,|f p z|≤C*effectiveFactorialLengthWeight U V p)
    (hRect : ∀ᵐ z ∂μ,Tendsto (fun K : ℕ=>∑ p∈range K ×ˢ range K,f p z)
      atTop (𝓝 (g z))) :
    Tendsto (fun K : ℕ=>∑ p∈range K ×ˢ range K,∫ z,f p z ∂μ)
      atTop (𝓝 (∫ z,g z ∂μ)) := by
  let B := C*Real.exp (U+V)
  have hI (p : ℕ×ℕ) : Integrable (f p) μ := by
    refine Integrable.mono' (integrable_const (C*effectiveFactorialLengthWeight U V p))
      (hMeas p).aestronglyMeasurable ?_
    filter_upwards [hBound] with z hz
    simpa only [Real.norm_eq_abs] using hz p
  have hSum (K : ℕ) : (∑ p∈range K ×ˢ range K,∫ z,f p z ∂μ)=
      ∫ z,∑ p∈range K ×ˢ range K,f p z ∂μ :=
    (integral_finset_sum _ (fun p _=>hI p)).symm
  simp_rw [hSum]
  refine tendsto_integral_of_dominated_convergence (fun _=>B) ?_ (integrable_const _) ?_ hRect
  · intro K
    exact (Finset.measurable_sum _ (fun p _=>hMeas p)).aestronglyMeasurable
  · intro K
    filter_upwards [hBound] with z hz
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (fun p _=>hz p)).trans ?_
    rw [←Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hC
    have h := effective_rectangular_genfun_factorial (range K) (range K)
      (B:=1) hU hV (by norm_num)
    simpa only [B,one_pow,one_mul] using h

#print axioms effective_proxy_phase_rectangle_integral_limit
end
end JSP960.TrueFourCycle
