module

public import TrueFourCycleEffectiveSignedResourceProxyHistoryMask
@[expose] public section

namespace JSP960.TrueFourCycle
open Set
noncomputable section

variable {I T : Type*} [Fintype I] [Fintype T]

/-- Finite physical proxy: history only advances at incident edge/face
slots. The root and all real history equations are unchanged. -/
theorem effective_proxy_masked_native_exists (row : I→Finset T) (l r : I→T→I)
    (m : ℝ→I→ℝ) (J P K Ψ C : ℝ→I→T→ℝ) {ρ S A B : ℝ}
    (hρ : 0≤ρ) (hρ₁ : ρ≤1) (hS : 0≤S) (hA : 0≤A) (hB : 0≤B)
    (hm : ∀ t∈Icc 0 S,∀ e,0 ≤ m t e)
    (hNum : ∀ t∈Icc 0 S,∀ e q,(1+ρ)*m t e+|P t e q|≤A)
    (hDen : ∀ t∈Icc 0 S,∀ e q,J t e q+ρ+K t e q≤1/2)
    (hΨ : ∀ t∈Icc 0 S,∀ e q,|Ψ t e q|≤B) (hC : ∀ t∈Icc 0 S,∀ e q,|C t e q|≤B)
    (hmc : ∀ e,ContinuousOn (fun t=>m t e) (Icc 0 S))
    (hJc : ∀ e q,ContinuousOn (fun t=>J t e q) (Icc 0 S))
    (hPc : ∀ e q,ContinuousOn (fun t=>P t e q) (Icc 0 S))
    (hKc : ∀ e q,ContinuousOn (fun t=>K t e q) (Icc 0 S))
    (hΨc : ∀ e q,ContinuousOn (fun t=>Ψ t e q) (Icc 0 S))
    (hCc : ∀ e q,ContinuousOn (fun t=>C t e q) (Icc 0 S)) :
    ∃ X : ℝ→EffectiveProxyState I T, X 0=(fun _=>1,fun _ _=>0) ∧ ContinuousOn X (Icc 0 S) ∧
      (∀ t∈Icc 0 S,HasDerivWithinAt X
        (effectiveProxyHistoryMask row (effectiveProxyClippedField row l r m J P K Ψ C ρ t (X t))) (Icc 0 S) t) ∧
      ∀ t∈Ioo 0 S,effectiveProxyInBox m J ρ t (X t)→
        HasDerivAt X (effectiveProxyHistoryMask row (effectiveProxyOrdinaryField row l r P K Ψ C t (X t))) t := by
  let F := effectiveProxyClippedField row l r m J P K Ψ C ρ
  obtain ⟨cap,L,hCap,hLip,hTime,hBound⟩ := effective_proxy_clipped_field_picard_data
    row l r m J P K Ψ C hρ hρ₁ hA hB hm hNum hDen hΨ hC hmc hJc hPc hKc hΨc hCc
  obtain ⟨x,h0,hcont,hd,hdi⟩ := effective_proxy_history_masked_picard row F
    (fun _=>1,fun _ _=>0) hS hCap hLip hTime hBound
  refine ⟨x,h0,hcont,hd,?_⟩
  intro t ht hbox
  have H := hdi t ht
  change HasDerivAt x (effectiveProxyHistoryMask row
    (effectiveProxyClippedField row l r m J P K Ψ C ρ t (x t))) t at H
  rw [effective_proxy_clipped_field_eq_of_box row l r m J P K Ψ C ρ t (x t) hbox] at H
  exact H

#print axioms effective_proxy_masked_native_exists
end
end JSP960.TrueFourCycle
