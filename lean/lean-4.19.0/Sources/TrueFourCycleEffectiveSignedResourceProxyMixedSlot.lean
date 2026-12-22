module

public import TrueFourCycleEffectiveSignedResourceProxyL1History
public import TrueFourCycleEffectiveSignedResourceProxyMixedTime
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset
open scoped Interval BigOperators
noncomputable section

theorem effective_proxy_mixed_slot_payment {I T : Type*} (Ψ : ℝ→ℝ→I→T→ℝ) (C : ℝ→I→T→ℝ)
    (e : I) (q : T) {t Q : ℝ} (ht : 0≤t) (hQ : 0<Q)
    (hΨ : Continuous (fun s=>Ψ t s e q)) (hC : Continuous (fun s=>C s e q)) :
    4*(|effectiveProxyMixedSource Ψ t e q|/Q)+4*|effectiveProxyNeutralSource C t e q|≤
      4*( (∫ s in (0:ℝ)..t,|Ψ t s e q|+2*Q*|C s e q|)/Q) := by
  have ha : |effectiveProxyMixedSource Ψ t e q|≤∫ s in (0:ℝ)..t,|Ψ t s e q| :=
    intervalIntegral.abs_integral_le_integral_abs ht
  have hb : |effectiveProxyNeutralSource C t e q|≤∫ s in (0:ℝ)..t,|C s e q| :=
    intervalIntegral.abs_integral_le_integral_abs ht
  have H := div_le_div_of_nonneg_right ha hQ.le
  have hInt : 0≤∫ s in (0:ℝ)..t,|C s e q| :=
    intervalIntegral.integral_nonneg ht (fun _ _=>abs_nonneg _)
  have hκ : 4*|effectiveProxyNeutralSource C t e q|≤8*(∫ s in (0:ℝ)..t,|C s e q|) := by linarith only [hInt,hb]
  have hE : (∫ s in (0:ℝ)..t,|Ψ t s e q|+2*Q*|C s e q|)/Q =
      (∫ s in (0:ℝ)..t,|Ψ t s e q|)/Q+2*(∫ s in (0:ℝ)..t,|C s e q|) := by
    rw [intervalIntegral.integral_add (g := fun s => 2 * Q * |C s e q|)
      (hΨ.abs.intervalIntegrable 0 t)
      ((continuous_const.mul hC.abs).intervalIntegrable 0 t),intervalIntegral.integral_const_mul]
    field_simp [hQ.ne']
  rw [hE]
  linarith only [H,hκ]

#print axioms effective_proxy_mixed_slot_payment
end
end JSP960.TrueFourCycle
