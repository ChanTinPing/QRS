module

public import TrueFourCycleEffectiveSignedResourceProxyConstruct
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Metric
open scoped Classical NNReal
noncomputable section

variable {I T : Type*} [Fintype I] [Fintype T]

/-- The rectangular coding carries dummy history coordinates. This
projection leaves every actual root derivative alone, and nulls exactly
those history derivatives with no physical incidence. -/
def effectiveProxyHistoryMask (row : I→Finset T) (x : EffectiveProxyState I T) :
    EffectiveProxyState I T := (x.1,fun e q=>if q∈row e then x.2 e q else 0)

theorem effective_proxy_history_mask_norm (row : I→Finset T) (x : EffectiveProxyState I T) :
    ‖effectiveProxyHistoryMask row x‖≤‖x‖ := by
  apply max_le
  · exact le_max_left _ _
  · have h : 0≤‖x‖ := norm_nonneg _
    apply (pi_norm_le_iff_of_nonneg h).mpr
    intro e
    apply (pi_norm_le_iff_of_nonneg h).mpr
    intro q
    change ‖if q∈row e then x.2 e q else 0‖≤‖x‖
    split_ifs
    · exact ((norm_le_pi_norm (x.2 e) q).trans (norm_le_pi_norm x.2 e)).trans (le_max_right _ _)
    · simpa only [norm_zero] using h

omit [Fintype I] [Fintype T] in
theorem effective_proxy_history_mask_sub (row : I→Finset T) (x y : EffectiveProxyState I T) :
    effectiveProxyHistoryMask row (x-y)=effectiveProxyHistoryMask row x-effectiveProxyHistoryMask row y := by
  apply Prod.ext
  · rfl
  · funext e q
    change (if q∈row e then x.2 e q-y.2 e q else 0)=
      (if q∈row e then x.2 e q else 0)-(if q∈row e then y.2 e q else 0)
    split_ifs <;> simp

theorem effective_proxy_history_mask_lipschitz (row : I→Finset T) :
    LipschitzWith 1 (effectiveProxyHistoryMask row) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,←effective_proxy_history_mask_sub]
  exact effective_proxy_history_mask_norm row (x-y)

theorem effective_proxy_history_masked_picard (row : I→Finset T)
    (F : ℝ→EffectiveProxyState I T→EffectiveProxyState I T) (x₀ : EffectiveProxyState I T)
    {S C : ℝ} {L : ℝ≥0} (hS : 0≤S) (hC : 0≤C)
    (hLip : ∀ t∈Icc 0 S,LipschitzWith L (F t))
    (hTime : ∀ x,ContinuousOn (fun t=>F t x) (Icc 0 S))
    (hBound : ∀ t∈Icc 0 S,∀ x,‖F t x‖≤C) :
    ∃ x : ℝ→EffectiveProxyState I T, x 0=x₀ ∧ ContinuousOn x (Icc 0 S) ∧
      (∀ t∈Icc 0 S,HasDerivWithinAt x (effectiveProxyHistoryMask row (F t (x t))) (Icc 0 S) t) ∧
      ∀ t∈Ioo 0 S,HasDerivAt x (effectiveProxyHistoryMask row (F t (x t))) t := by
  have h := effective_proxy_history_mask_lipschitz row
  refine effective_proxy_bounded_picard (fun t x=>effectiveProxyHistoryMask row (F t x))
    x₀ hS hC (L:=L) ?_ (fun x=>h.continuous.comp_continuousOn (hTime x)) ?_
  · intro t ht
    change LipschitzWith L (effectiveProxyHistoryMask row ∘ F t)
    simpa only [one_mul] using h.comp (hLip t ht)
  · intro t ht x
    exact (effective_proxy_history_mask_norm row _).trans (hBound t ht x)

#print axioms effective_proxy_history_masked_picard
end
end JSP960.TrueFourCycle
