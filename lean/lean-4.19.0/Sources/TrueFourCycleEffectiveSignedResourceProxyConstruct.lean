module

public import TrueFourCycleEffectiveSignedResourceProxyField
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Metric
open scoped Classical NNReal BigOperators
noncomputable section

variable {I T : Type*} [Fintype I] [Fintype T]

def effectiveProxyOrdinaryOmitted (P K : ℝ→I→T→ℝ) (t : ℝ)
    (X : EffectiveProxyState I T) (e : I) (q : T) : ℝ :=
  (X.1 e+P t e q)/(1-X.2 e q-K t e q)

def effectiveProxyOrdinaryField (row : I→Finset T) (l r : I→T→I) (P K Ψ C : ℝ→I→T→ℝ)
    (t : ℝ) (X : EffectiveProxyState I T) : EffectiveProxyState I T :=
  effectiveProxyRHS row l r Ψ C (effectiveProxyOrdinaryOmitted P K t X) t

def effectiveProxyInBox (m : ℝ→I→ℝ) (J : ℝ→I→T→ℝ) (ρ t : ℝ) (X : EffectiveProxyState I T) : Prop :=
  (∀ e,(1-ρ)*m t e≤X.1 e ∧ X.1 e≤(1+ρ)*m t e) ∧
    ∀ e q,J t e q-ρ≤X.2 e q ∧ X.2 e q≤J t e q+ρ

omit [Fintype I] [Fintype T] in
theorem effective_proxy_clipped_field_eq_of_box (row : I→Finset T) (l r : I→T→I)
    (m : ℝ→I→ℝ) (J P K Ψ C : ℝ→I→T→ℝ) (ρ t : ℝ)
    (X : EffectiveProxyState I T) (hX : effectiveProxyInBox m J ρ t X) :
    effectiveProxyClippedField row l r m J P K Ψ C ρ t X =
      effectiveProxyOrdinaryField row l r P K Ψ C t X := by
  unfold effectiveProxyClippedField effectiveProxyOrdinaryField
  congr 1
  funext e q
  unfold effectiveProxyMovingOmitted effectiveProxyOrdinaryOmitted
    effectiveProxyMovingRoot effectiveProxyMovingHistory
  rw [effective_proxy_clip_id (hX.1 e).1 (hX.1 e).2,
    effective_proxy_clip_id (hX.2 e q).1 (hX.2 e q).2]

set_option maxHeartbeats 5600000 in
/-- Exact finite clipped proxy ODE in physical time. The real marked
source functions are inputs, unchanged by the clipping. -/
theorem effective_proxy_clipped_field_picard_data (row : I→Finset T) (l r : I→T→I)
    (m : ℝ→I→ℝ) (J P K Ψ C : ℝ→I→T→ℝ) {ρ S A B : ℝ}
    (hρ : 0≤ρ) (hρ₁ : ρ≤1) (hA : 0≤A) (hB : 0≤B)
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
    let F := effectiveProxyClippedField row l r m J P K Ψ C ρ
    ∃ (cap : ℝ) (L : ℝ≥0), 0≤cap ∧
      (∀ t∈Icc 0 S,LipschitzWith L (F t)) ∧
      (∀ x,ContinuousOn (fun t=>F t x) (Icc 0 S)) ∧
      ∀ t∈Icc 0 S,∀ x,‖F t x‖≤cap := by
  dsimp only
  let U : ℝ := 2*A
  let F := effectiveProxyClippedField row l r m J P K Ψ C ρ
  let Λ : ℝ := ((Fintype.card T:ℝ)*(3*U^2+B)+2*U)*(2+4*A)
  let L := Real.toNNReal Λ
  have hU : 0≤U := by unfold U; positivity
  have hΛ : 0≤Λ := by unfold Λ; positivity
  have hLip (t : ℝ) (ht : t∈Icc 0 S) : LipschitzWith L (F t) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    change ‖F t x-F t y‖≤(L:ℝ)*‖x-y‖
    unfold L
    rw [Real.coe_toNNReal _ hΛ]
    let O := effectiveProxyMovingOmitted m J P K ρ t x
    let V := effectiveProxyMovingOmitted m J P K ρ t y
    have hO (e q) := (effective_proxy_omitted_clipped_cap_lip m J P K hρ hρ₁ hA x y e q
      (hm t ht e) (hNum t ht e q) (hDen t ht e q)).1
    have hV (e q) := (effective_proxy_omitted_clipped_cap_lip m J P K hρ hρ₁ hA y x e q
      (hm t ht e) (hNum t ht e q) (hDen t ht e q)).1
    have hD (e q) := (effective_proxy_omitted_clipped_cap_lip m J P K hρ hρ₁ hA x y e q
      (hm t ht e) (hNum t ht e q) (hDen t ht e q)).2
    exact (effective_proxy_rhs_lip row l r Ψ C O V t hU hB
      (show 0≤(2+4*A)*‖x-y‖ by positivity) hO hV (hC t ht) hD).trans_eq (by unfold Λ; ring)
  have hTime (x : EffectiveProxyState I T) : ContinuousOn (fun t=>F t x) (Icc 0 S) := by
    have hL (e q) : ContinuousOn (fun t=>effectiveProxyMovingOmitted m J P K ρ t x e q) (Icc 0 S) :=
      effective_proxy_omitted_clipped_time_cont m J P K hρ x e q (hmc _) (hJc _ _) (hPc _ _) (hKc _ _)
        (fun t ht=>hDen t ht _ _)
    apply ContinuousOn.prodMk
    · apply continuousOn_pi.mpr
      intro e
      apply ContinuousOn.neg
      apply continuousOn_finset_sum
      intro q _
      exact ((((hL e q).mul (hL (l e q) q)).mul (hL (r e q) q)).add (hΨc e q)).add ((hL e q).mul (hCc e q))
    · apply continuousOn_pi.mpr
      intro e
      apply continuousOn_pi.mpr
      intro q
      exact (hL (l e q) q).mul (hL (r e q) q)
  let cap := (Fintype.card T:ℝ)*(U^3+B+U*B)+U^2
  have hCap : 0≤cap := by unfold cap; positivity
  have hBound (t : ℝ) (ht : t∈Icc 0 S) (x : EffectiveProxyState I T) : ‖F t x‖≤cap :=
    effective_proxy_rhs_cap row l r Ψ C (effectiveProxyMovingOmitted m J P K ρ t x) t hU hB
      (fun e q=>(effective_proxy_omitted_clipped_cap_lip m J P K hρ hρ₁ hA x x e q
        (hm t ht e) (hNum t ht e q) (hDen t ht e q)).1) (hΨ t ht) (hC t ht)
  exact ⟨cap,L,hCap,hLip,hTime,hBound⟩

set_option maxHeartbeats 5600000 in
theorem effective_proxy_clipped_native_exists (row : I→Finset T) (l r : I→T→I)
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
        (effectiveProxyClippedField row l r m J P K Ψ C ρ t (X t)) (Icc 0 S) t) ∧
      ∀ t∈Ioo 0 S,effectiveProxyInBox m J ρ t (X t)→
        HasDerivAt X (effectiveProxyOrdinaryField row l r P K Ψ C t (X t)) t := by
  let F := effectiveProxyClippedField row l r m J P K Ψ C ρ
  obtain ⟨cap,L,hCap,hLip,hTime,hBound⟩ := effective_proxy_clipped_field_picard_data
    row l r m J P K Ψ C hρ hρ₁ hA hB hm hNum hDen hΨ hC hmc hJc hPc hKc hΨc hCc
  obtain ⟨x,h0,hcont,hd,hdi⟩ := effective_proxy_bounded_picard F (fun _=>1,fun _ _=>0)
    hS hCap hLip hTime hBound
  refine ⟨x,h0,hcont,hd,?_⟩
  intro t ht hbox
  have H := hdi t ht
  change HasDerivAt x (effectiveProxyClippedField row l r m J P K Ψ C ρ t (x t)) t at H
  rw [effective_proxy_clipped_field_eq_of_box row l r m J P K Ψ C ρ t (x t) hbox] at H
  exact H

#print axioms effective_proxy_clipped_field_picard_data
#print axioms effective_proxy_clipped_native_exists
end
end JSP960.TrueFourCycle
