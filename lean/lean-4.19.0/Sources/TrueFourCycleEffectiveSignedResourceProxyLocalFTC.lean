module

public import TrueFourCycleEffectiveSignedResourceProxyStopMargin
public import TrueFourCycleEffectiveSignedResourceProxyLocalRow
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set
open scoped Interval
noncomputable section

/-- Bounds the sup norm by integrating a common continuous absolute row
envelope. The ODE only needs to hold in the interior of the stopped interval. -/
theorem effective_proxy_norm_le_integrated_rows {I : Type*} [Fintype I]
    (z v : ℝ→I→ℝ) (F : ℝ→ℝ) {S : ℝ}
    (hz : ContinuousOn z (Icc 0 S)) (h0 : z 0=0)
    (hv : ∀ i,ContinuousOn (fun t=>v t i) (Icc 0 S))
    (hF : ContinuousOn F (Icc 0 S)) (hF₀ : ∀ t∈Icc 0 S,0≤F t)
    (hD : ∀ t∈Ioo 0 S,∀ i,HasDerivAt (fun s=>z s i) (v t i) t)
    (hB : ∀ t∈Icc 0 S,∀ i,|v t i|≤F t) :
    ∀ t∈Icc 0 S,‖z t‖≤∫ s in (0:ℝ)..t,F s := by
  intro t ht
  have hs : Icc 0 t ⊆ Icc 0 S := fun s h=>⟨h.1,h.2.trans ht.2⟩
  have hFi : IntervalIntegrable F volume 0 t :=
    (hF.mono hs).intervalIntegrable_of_Icc ht.1
  have hFi₀ : 0≤∫ s in (0:ℝ)..t,F s :=
    intervalIntegral.integral_nonneg ht.1 (fun s h=>hF₀ s (hs h))
  apply (pi_norm_le_iff_of_nonneg hFi₀).mpr
  intro i
  have hvi : IntervalIntegrable (fun s=>v s i) volume 0 t :=
    ((hv i).mono hs).intervalIntegrable_of_Icc ht.1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    ((continuousOn_pi.mp hz i).mono hs)
    (fun s hs'=>hD s ⟨hs'.1,hs'.2.trans_le ht.2⟩ i) hvi
  have hi : z 0 i=0 := congrFun h0 i
  rw [hi,sub_zero] at h
  rw [Real.norm_eq_abs,←h]
  exact (intervalIntegral.abs_integral_le_integral_abs ht.1).trans
    (intervalIntegral.integral_mono_on ht.1 hvi.abs hFi (fun s h=>hB s (hs h) i))

#print axioms effective_proxy_norm_le_integrated_rows
end
end JSP960.TrueFourCycle
