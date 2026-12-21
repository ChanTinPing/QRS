module

public import TrueFourCycleEffectiveSignedResourceProxyPathMixedPositiveFibre
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

/-- Keep the small relative factor in the native→common error.
Taking the O(1) estimate useful for mixed absolute forcing here
would erase one required factor of Q at the terminal horizon. -/
theorem effective_proxy_signed_relative_fibre_cost {X : Type*} [Fintype X]
    {L : ℕ} (μ : Fin L→Measure ℝ)
    (ν : X→EffectivePathLifeKey L→Measure ℝ)
    (t s A e δ : ℝ) (he : 0≤e) (hδ : 0≤δ) (hSmall : (2*(L:ℝ)+5)*δ≤1/2) :
    let P (x : X) := effectiveProxyPositiveMainBill μ (ν x) t s
    let Q (x : X) := effectiveProxyIndepOverlapBill μ (ν x) t s
    let ε := 2*(Fintype.card (EffectivePathLifeKey L):ℝ)*δ
    let α := (1+δ)*(ε*(1+δ)+2*δ)+δ
    let β := (1+δ)*(ε*(2+ε))+δ
    let Δ := 13*(2*(L:ℝ)+5)*δ
    |A-e*(∑ x,effectiveProxyPathCovariance μ (ν x) t s)|≤
      ∑ x,e*(α*P x+β*Q x) →
    |A-e*(∑ x,effectiveProxyPathCovariance μ (ν x) t s)|≤
      (e*Δ)*(∑ x,(P x+Q x)) := by
  intro P Q ε α β Δ hErr
  have hCard : Fintype.card (EffectivePathLifeKey L)=2*L+1 := by
    simp only [EffectivePathLifeKey,Fintype.card_sum,Fintype.card_fin]
    omega
  have hCmp : (Fintype.card (EffectivePathLifeKey L):ℝ)≤2*(L:ℝ)+5 := by
    rw [hCard]
    push_cast
    linarith
  have hαβ := effective_proxy_trim_relative_coefficients
    (show 1≤2*(L:ℝ)+5 by linarith [Nat.cast_nonneg (α:=ℝ) L]) (by positivity) hCmp hδ hSmall
  have hp (x : X) : 0≤P x := by
    unfold P effectiveProxyPositiveMainBill effectiveProxyProbeProbability
    positivity
  have hq (x : X) : 0≤Q x := by
    unfold Q effectiveProxyIndepOverlapBill
    dsimp only
    exact sum_nonneg fun k _=>sum_nonneg fun l _=>by split <;> positivity
  refine hErr.trans ?_
  rw [mul_sum]
  exact sum_le_sum fun x _=>
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hαβ.1 (hp x))
      (mul_le_mul_of_nonneg_right hαβ.2 (hq x))) he).trans_eq (by unfold Δ;ring)

#print axioms effective_proxy_signed_relative_fibre_cost
end
end JSP960.TrueFourCycle
