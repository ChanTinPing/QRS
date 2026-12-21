module

public import TrueFourCycleEffectiveSignedResourceProxyPositiveMarkSeries
public import TrueFourCycleEffectiveSignedResourceProxyTwoStepSimple
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open scoped Interval BigOperators
noncomputable section

/-- Roster estimate for the shared-mark sector. For each length pair
one has already grouped the actual physical supports and paid the
two-step factor. The proof sums these **positive** masses before
converting back to horizon units. -/
theorem effective_proxy_positive_mark_roster {F : Type*} (s t : Finset ℕ)
    (roster : (ℕ×ℕ)→Finset F) (mass : ℝ→(ℕ×ℕ)→F→ℝ)
    {U V α K : ℝ} (hU : 0≤U) (hV : 0≤V) (hα : 1≤α) (hK : 0≤K)
    (hCont : ∀ p∈s ×ˢ t,∀ f∈roster p,Continuous (fun x=>mass x p f))
    (hRoot : ∀ x∈Icc 0 (min U V),∀ p∈s ×ˢ t,
      (∑ f∈roster p,|mass x p f|) ≤ K*Real.exp x*
          (α^(p.1+p.2)*effectiveFactorialLengthWeight (U-x) (V-x) p)) :
    (∑ p∈s ×ˢ t, |∑ f∈roster p,∫ x in (0:ℝ)..min U V,mass x p f|)≤K*Real.exp (α*(U+V)) := by
  let R := min U V
  have hR : 0≤R := le_min hU hV
  let f := fun x=>(∑ p∈s ×ˢ t,∑ f∈roster p,|mass x p f|)
  let g := fun x=>K*(Real.exp x*(∑ p∈s ×ˢ t,
    α^(p.1+p.2)*effectiveFactorialLengthWeight (U-x) (V-x) p))
  have hf : Continuous f := continuous_finset_sum _ fun p hp=>
    continuous_finset_sum _ fun f hf=>(hCont p hp f hf).abs
  have hg : Continuous g := by
    unfold g
    refine continuous_const.mul (Real.continuous_exp.mul (continuous_finset_sum _ fun p _=>?_))
    unfold effectiveFactorialLengthWeight
    fun_prop
  have hfg (x : ℝ) (hx : x∈Icc 0 R) : f x≤g x := by
    unfold f g
    rw [←mul_assoc,mul_sum]
    exact sum_le_sum fun p hp=>hRoot x hx p hp
  calc
    _ ≤ ∑ p∈s ×ˢ t,∑ f∈roster p,∫ x in (0:ℝ)..R,|mass x p f| := by
      apply sum_le_sum
      intro p hp
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact sum_le_sum fun f _=>intervalIntegral.abs_integral_le_integral_abs hR
    _ = ∫ x in (0:ℝ)..R,f x := by
      unfold f
      rw [intervalIntegral.integral_finset_sum]
      · apply sum_congr rfl
        intro p hp
        rw [intervalIntegral.integral_finset_sum]
        exact fun f hf=>(hCont p hp f hf).abs.intervalIntegrable _ _
      · exact fun p hp=>(continuous_finset_sum _ fun f hf=>(hCont p hp f hf).abs).intervalIntegrable _ _
    _ ≤ ∫ x in (0:ℝ)..R,g x :=
      intervalIntegral.integral_mono_on hR (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) hfg
    _ ≤ _ := by
      unfold g R
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (effective_proxy_positive_mark_series s t hU hV hα) hK

#print axioms effective_proxy_positive_mark_roster
end
end JSP960.TrueFourCycle
