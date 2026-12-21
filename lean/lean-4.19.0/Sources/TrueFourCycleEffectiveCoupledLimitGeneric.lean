module

public import TrueFourCycleEffectiveMeetingCoupledLimit
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Filter Finset
open scoped Topology BigOperators
noncomputable section

theorem effective_coupled_integral_limit_from_rectangles {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : (ℕ×ℕ)→X→ℝ) (g : X→ℝ)
    {U V C : ℝ} (hU : 0≤U) (hV : 0≤V) (hC : 0≤C)
    (hMeas : ∀ p, Measurable (f p))
    (hBound : ∀ᵐ z ∂μ,∀ p, |f p z|≤C*effectiveFactorialLengthWeight U V p)
    (hRect : ∀ᵐ z ∂μ,Tendsto (fun K : ℕ=>∑ p∈range K ×ˢ range K,f p z) atTop (𝓝 (g z))) :
    Tendsto (fun K : ℕ=>∫ z,∑ p∈effectiveSharedLengthIndex K,f p z ∂μ) atTop
      (𝓝 (∫ z,g z ∂μ)) := by
  let B := C*Real.exp (2*(U+V))
  refine tendsto_integral_of_dominated_convergence (fun _=>B) ?_ (integrable_const _) ?_ ?_
  · intro K
    exact (Finset.measurable_sum _ (fun p _=>hMeas p)).aestronglyMeasurable
  · intro K
    filter_upwards [hBound] with z hz
    have hN (p : ℕ×ℕ) : 0≤effectiveFactorialLengthWeight U V p := by
      unfold effectiveFactorialLengthWeight
      positivity
    rw [Real.norm_eq_abs]
    calc
      _ ≤ ∑ p∈effectiveSharedLengthIndex K,|f p z| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p∈effectiveSharedLengthIndex K,C*effectiveFactorialLengthWeight U V p :=
        Finset.sum_le_sum (fun p _=>hz p)
      _ ≤ ∑ p∈range K ×ˢ range K,C*effectiveFactorialLengthWeight U V p :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun _ hp=>(mem_filter.mp hp).1)
          (fun p _ _=>mul_nonneg hC (hN p))
      _ ≤ B := by
        unfold B
        rw [←Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ hC
        have h := effective_rectangular_genfun_factorial (range K) (range K)
          (B:=1) hU hV (by norm_num)
        simp only [one_pow,one_mul] at h
        exact h.trans (Real.exp_le_exp.mpr (by linarith))
  · filter_upwards [hBound,hRect] with z hz hR
    let R := fun K : ℕ=>∑ p∈range K ×ˢ range K,f p z
    let S := fun K : ℕ=>∑ p∈effectiveSharedLengthIndex K,f p z
    have hT : Tendsto (fun K=>R K-S K) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero' (g:=fun K : ℕ=>2*B*(1/2:ℝ)^K)
        (Eventually.of_forall (fun _=>norm_nonneg _)) ?_ ?_
      · filter_upwards [eventually_ge_atTop (2:ℕ)] with K hK
        rw [Real.norm_eq_abs]
        have ht := effective_shared_factor_coupled_tail_scaled K hK (fun p=>f p z) hU hV hC (fun p _=>hz p)
        refine ht.trans (le_of_eq ?_)
        have he : K-1+1=K := by omega
        change B/(2:ℝ)^(K-1)=2*B*(1/2:ℝ)^K
        calc
          B/(2:ℝ)^(K-1) = 2*B/(2:ℝ)^K := by
            have hp := congrArg (fun j : ℕ=>(2:ℝ)^j) he
            change (2:ℝ)^(K-1+1)=(2:ℝ)^K at hp
            rw [pow_succ] at hp
            rw [←hp]; ring
          _ = 2*B*(1/2:ℝ)^K := by rw [div_pow,one_pow]; ring
      · have h := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x:=(1/2:ℝ)) (by norm_num)
        simpa using (tendsto_const_nhds (x:=2*B)).mul h
    change Tendsto R atTop (𝓝 (g z)) at hR
    have hS := hR.sub hT
    simpa only [sub_zero, sub_sub_cancel] using hS

#print axioms effective_coupled_integral_limit_from_rectangles
end
end JSP960.TrueFourCycle
