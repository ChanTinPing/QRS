module

public import TrueFourCycleEffectiveSignedResourceProxyConstruct
public import TrueFourCycleEffectiveRelativeCoreFirstExit
public import TrueFourCycleEffectiveRelativeCoreClamp
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators
noncomputable section

variable {I T : Type*} [Fintype I] [Fintype T]

def effectiveProxyDeviation (m : ℝ→I→ℝ) (J : ℝ→I→T→ℝ) (t : ℝ)
    (X : EffectiveProxyState I T) : EffectiveProxyState I T :=
  (fun e=>X.1 e/m t e-1, fun e q=>X.2 e q-J t e q)

theorem effective_proxy_dev_iff_box (m : ℝ→I→ℝ) (J : ℝ→I→T→ℝ) (t : ℝ)
    (X : EffectiveProxyState I T) {ρ : ℝ} (hρ : 0≤ρ) (hm : ∀ e,0 < m t e) :
    ‖effectiveProxyDeviation m J t X‖≤ρ ↔ effectiveProxyInBox m J ρ t X := by
  change (max ‖fun e=>X.1 e/m t e-1‖ ‖fun e q=>X.2 e q-J t e q‖≤ρ) ↔ _
  rw [max_le_iff,pi_norm_le_iff_of_nonneg hρ,pi_norm_le_iff_of_nonneg hρ]
  simp only [pi_norm_le_iff_of_nonneg hρ,Real.norm_eq_abs]
  unfold effectiveProxyInBox
  constructor
  · intro h
    refine ⟨fun e=>?_,fun e q=>?_⟩
    · have H := abs_le.mp (h.1 e)
      exact ⟨(le_div_iff₀ (hm e)).mp (by linarith only [H.1]),
        (div_le_iff₀ (hm e)).mp (by linarith only [H.2])⟩
    · have H := abs_le.mp (h.2 e q)
      exact ⟨by linarith only [H.1],by linarith only [H.2]⟩
  · intro h
    refine ⟨fun e=>abs_le.mpr ⟨?_,?_⟩,fun e q=>abs_le.mpr ⟨?_,?_⟩⟩
    · have H := (le_div_iff₀ (hm e)).mpr (h.1 e).1
      linarith only [H]
    · have H := (div_le_iff₀ (hm e)).mpr (h.1 e).2
      linarith only [H]
    · linarith only [(h.2 e q).1]
    · linarith only [(h.2 e q).2]

omit [Fintype I] [Fintype T] in
theorem effective_proxy_deviation_continuous_on {S : ℝ} (m : ℝ→I→ℝ) (J : ℝ→I→T→ℝ)
    (X : ℝ→EffectiveProxyState I T) (hx : ContinuousOn X (Icc 0 S))
    (hm : ∀ t∈Icc 0 S,∀ e,0 < m t e)
    (hmc : ∀ e,ContinuousOn (fun t=>m t e) (Icc 0 S))
    (hJc : ∀ e q,ContinuousOn (fun t=>J t e q) (Icc 0 S)) :
    ContinuousOn (fun t=>effectiveProxyDeviation m J t (X t)) (Icc 0 S) := by
  apply ContinuousOn.prodMk
  · apply continuousOn_pi.mpr
    intro e
    have H : ContinuousOn (fun t=>(X t).1 e) (Icc 0 S) :=
      (continuousOn_pi.mp hx.fst) e
    exact (H.div (hmc e) (fun t ht=>(hm t ht e).ne')).sub continuousOn_const
  · apply continuousOn_pi.mpr
    intro e
    apply continuousOn_pi.mpr
    intro q
    have H : ContinuousOn (fun t=>(X t).2 e q) (Icc 0 S) :=
      (continuousOn_pi.mp ((continuousOn_pi.mp hx.snd) e)) q
    exact H.sub (hJc e q)

set_option maxHeartbeats 3900000 in
theorem effective_proxy_unclip_by_improved_box (row : I→Finset T) (l r : I→T→I)
    (m : ℝ→I→ℝ) (J P K Ψ C : ℝ→I→T→ℝ) {ρ ρ' S : ℝ}
    (hρ : 0<ρ) (hρ' : 0≤ρ') (hMargin : ρ'<ρ) (hS : 0≤S)
    (X : ℝ→EffectiveProxyState I T) (hX : ContinuousOn X (Icc 0 S))
    (hm : ∀ t∈Icc 0 S,∀ e,0 < m t e)
    (hmc : ∀ e,ContinuousOn (fun t=>m t e) (Icc 0 S))
    (hJc : ∀ e q,ContinuousOn (fun t=>J t e q) (Icc 0 S))
    (hInitial : ‖effectiveProxyDeviation m J 0 (X 0)‖<ρ)
    (hODE : ∀ t∈Icc 0 S,HasDerivWithinAt X
      (effectiveProxyClippedField row l r m J P K Ψ C ρ t (X t)) (Icc 0 S) t)
    (hImprove : ∀ t∈Icc 0 S,(∀ s∈Icc 0 t,effectiveProxyInBox m J ρ s (X s)) →
      ‖effectiveProxyDeviation m J t (X t)‖≤ρ') :
    (∀ t∈Icc 0 S,effectiveProxyInBox m J ρ' t (X t)) ∧
    ∀ t∈Icc 0 S,HasDerivWithinAt X
      (effectiveProxyOrdinaryField row l r P K Ψ C t (X t)) (Icc 0 S) t := by
  let f := fun t=>‖effectiveProxyDeviation m J t (X t)‖
  have hfc : ContinuousOn f (Icc 0 S) := (effective_proxy_deviation_continuous_on m J X hX hm hmc hJc).norm
  let G := fun t=>f (degreeGateWindowClamp S t)
  have hG : Continuous G := effective_core_clamp_continuous hS hfc
  have hGeq (t : ℝ) (ht : t∈Icc 0 S) : G t=f t := by
    unfold G
    rw [effective_core_window_clamp_eq ht]
  have hInit : G 0<ρ := by rw [hGeq _ ⟨le_rfl,hS⟩]; exact hInitial
  have hC : ∀ t∈Icc 0 S,G t≤ρ' := effective_core_continuous_bootstrap hMargin G hG hInit
    (fun t ht hs=>by
      rw [hGeq _ ht]
      apply hImprove t ht
      intro s hs'
      have hsS : s∈Icc 0 S := ⟨hs'.1,hs'.2.trans ht.2⟩
      refine (effective_proxy_dev_iff_box m J s (X s) hρ.le (hm s hsS)).mp ?_
      change f s≤ρ
      rw [←hGeq _ hsS]
      exact hs s hs')
  have hFinal (t : ℝ) (ht : t∈Icc 0 S) : f t≤ρ' := by rw [←hGeq _ ht]; exact hC t ht
  refine ⟨fun t ht=>(effective_proxy_dev_iff_box m J t (X t) hρ' (hm t ht)).mp (hFinal t ht),?_⟩
  intro t ht
  have hBox := (effective_proxy_dev_iff_box m J t (X t) hρ.le (hm t ht)).mp ((hFinal t ht).trans hMargin.le)
  have H := hODE t ht
  rw [effective_proxy_clipped_field_eq_of_box row l r m J P K Ψ C ρ t (X t) hBox] at H
  exact H

#print axioms effective_proxy_unclip_by_improved_box
end
end JSP960.TrueFourCycle
