module

public import TrueFourCycleEffectiveSignedResourceProxyMixedTime
public import TrueFourCycleEffectiveSignedResourceProxyMaskedConstruct
public import TrueFourCycleEffectiveSignedResourceProxyNativeBaseline
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory intervalIntegral JSP960.BookPrivateCavity
open scoped Interval
noncomputable section

variable {E T : Type*} [Fintype E] [Fintype T] [DecidableEq T]

/-- Native clipped candidate on physical time [0,1], built from actual
finite incidence rows and the two exact moving source integrals. -/
theorem effective_proxy_native_clipped (Γ : Catalog (E:=E) (T:=T))
    (hit : E→T→ℝ→ℝ) (Ψ : ℝ→ℝ→E→T→ℝ) (C : ℝ→E→T→ℝ)
    {ρ B : ℝ} (hρ : 0≤ρ) (hρ₁ : ρ≤1/16) (hB : 0≤B) (hB₁ : B≤1/8)
    (hh : ∀ e q,Continuous (hit e q))
    (hΨc : ∀ e q,Continuous (fun p : ℝ×ℝ=>Ψ p.1 p.2 e q))
    (hCc : ∀ e q,Continuous (fun s=>C s e q))
    (hΨ : ∀ t∈Icc (0:ℝ) 1,∀ s∈Icc 0 t,∀ e q,|Ψ t s e q|≤B)
    (hC : ∀ t∈Icc (0:ℝ) 1,∀ e q,|C t e q|≤B)
    (hPriv : ∀ t∈Icc (0:ℝ) 1,∀ e,0≤Γ.survive hit e t ∧ Γ.survive hit e t≤2 ∧
      ∀ q,effectiveProxyPrivateHistory Γ hit t e q≤1/16) :
    let m := fun t e=>Γ.survive hit e t
    let J := effectiveProxyPrivateHistory Γ hit
    let P := effectiveProxyMixedSource Ψ
    let K := effectiveProxyNeutralSource C
    let V := fun t e q=>Ψ t t e q
    ∃ X : ℝ→EffectiveProxyState E T, X 0=(fun _=>1,fun _ _=>0) ∧ ContinuousOn X (Icc 0 1) ∧
      (∀ t∈Icc 0 1,HasDerivWithinAt X
        (effectiveProxyHistoryMask Γ.offers
          (effectiveProxyClippedField Γ.offers Γ.left Γ.right m J P K V C ρ t (X t))) (Icc 0 1) t) ∧
      ∀ t∈Ioo 0 1,effectiveProxyInBox m J ρ t (X t)→
        HasDerivAt X
          (effectiveProxyHistoryMask Γ.offers
            (effectiveProxyOrdinaryField Γ.offers Γ.left Γ.right P K V C t (X t))) t := by
  intro m J P K V
  have hK (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (e : E) (q : T) : |K t e q|≤B :=
    (effective_proxy_neutral_source_bound C e q ht (hCc e q).continuousOn
      (fun s hs=>hC s hs e q)).trans (mul_le_of_le_one_left hB ht.2)
  have hP (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (e : E) (q : T) : |P t e q|≤B := by
    have hc : Continuous (fun s=>Ψ t s e q) := (hΨc e q).comp (continuous_const.prodMk continuous_id)
    refine (abs_integral_le_integral_abs ht.1).trans ?_
    have hi : IntervalIntegrable (fun _ : ℝ=>B) volume 0 t := intervalIntegrable_const
    refine (integral_mono_on ht.1 (hc.abs.intervalIntegrable 0 t) hi (fun s hs=>hΨ t ht s hs e q)).trans ?_
    simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    exact mul_le_of_le_one_left hB ht.2
  apply effective_proxy_masked_native_exists Γ.offers Γ.left Γ.right m J P K V C
    hρ (by linarith) (by norm_num) (A:=4) (by norm_num) hB
  · exact fun t ht e=>(hPriv t ht e).1
  · intro t ht e q
    have h := mul_le_mul ((show 1+ρ≤(17/16:ℝ) by linarith)) (hPriv t ht e).2.1
      (hPriv t ht e).1 (by norm_num)
    change (1+ρ)*Γ.survive hit e t+|P t e q|≤4
    linarith [h,hP t ht e q]
  · intro t ht e q
    have h := (hPriv t ht e).2.2 q
    exact (show J t e q+ρ+K t e q≤1/2 by linarith [h,(le_abs_self _).trans (hK t ht e q)])
  · intro t ht e q
    exact hΨ t ht t ⟨ht.1,le_rfl⟩ e q
  · exact hC
  · intro e
    unfold m Catalog.survive
    exact (continuous_finset_prod _ (fun q _=>continuous_const.sub (hh e q))).continuousOn
  · exact fun e q=>(effective_proxy_private_history_continuous Γ hit hh e q).continuousOn
  · exact fun e q=>(effective_proxy_mixed_source_continuous Ψ e q (hΨc e q)).continuousOn
  · intro e q
    exact (effective_proxy_mixed_source_continuous (fun _ s=>C s) e q ((hCc e q).comp continuous_snd)).continuousOn
  · intro e q
    exact ((hΨc e q).comp (continuous_id.prodMk continuous_id)).continuousOn
  · exact fun e q=>(hCc e q).continuousOn

#print axioms effective_proxy_native_clipped
end
end JSP960.TrueFourCycle
