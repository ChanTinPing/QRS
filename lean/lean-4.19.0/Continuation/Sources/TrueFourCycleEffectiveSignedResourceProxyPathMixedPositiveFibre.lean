module

public import TrueFourCycleEffectiveSignedResourceProxyPathNativeActiveFiberRebase
public import TrueFourCycleEffectiveSignedResourceProxyPathTrimRelativeCoefficients
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

/-- Positive mixed-time charge AFTER equality to the common
physical law. The coefficient here is bounded uniformly at short
relative trim, without using an actual marginal cap. -/
theorem effective_proxy_mixed_positive_fibre {X : Type*} [Fintype X]
    {L : ℕ} (μ : Fin L→Measure ℝ) [∀ j,IsProbabilityMeasure (μ j)]
    (ν : X→EffectivePathLifeKey L→Measure ℝ) [∀ x j,IsProbabilityMeasure (ν x j)]
    (t s A e δ : ℝ) (he : 0≤e) (hδ : 0≤δ)
    (hSmall : (2*(L:ℝ)+5)*δ≤1/2) :
    let P (x : X) := effectiveProxyPositiveMainBill μ (ν x) t s
    let Q (x : X) := effectiveProxyIndepOverlapBill μ (ν x) t s
    let ε := 2*(Fintype.card (EffectivePathLifeKey L):ℝ)*δ
    let α := (1+δ)*(ε*(1+δ)+2*δ)+δ
    let β := (1+δ)*(ε*(2+ε))+δ
    |A-e*(∑ x,effectiveProxyPathCovariance μ (ν x) t s)|≤
         ∑ x,e*(α*P x+β*Q x) →
    |A|≤8*e*(∑ x,(P x+Q x)) := by
  intro P Q ε α β hErr
  have hCard : Fintype.card (EffectivePathLifeKey L)=2*L+1 := by
    simp only [EffectivePathLifeKey,Fintype.card_sum,Fintype.card_fin]
    omega
  have hCmp : (Fintype.card (EffectivePathLifeKey L):ℝ)≤2*(L:ℝ)+5 := by
    rw [hCard];push_cast;linarith
  have hαβ := effective_proxy_trim_relative_coefficients
    (show 1≤2*(L:ℝ)+5 by linarith only [Nat.cast_nonneg (α:=ℝ) L]) (by positivity) hCmp hδ hSmall
  have hα : α≤7 := hαβ.1.trans (by nlinarith only [hSmall])
  have hβ : β≤7 := hαβ.2.trans (by nlinarith only [hSmall])
  have hp (x : X) : 0≤P x := by
    unfold P effectiveProxyPositiveMainBill effectiveProxyProbeProbability
    positivity
  have hq (x : X) : 0≤Q x := by
    unfold Q effectiveProxyIndepOverlapBill
    dsimp only
    exact sum_nonneg fun k _=>sum_nonneg fun l _=>by split <;> positivity
  let z := ∑ x,effectiveProxyPathCovariance μ (ν x) t s
  calc
    |A|=|(A-e*z)+e*z| := by congr 1; ring
    _ ≤ |A-e*z|+e*|z| := by simpa only [abs_mul,abs_of_nonneg he] using abs_add_le (A-e*z) (e*z)
    _ ≤ (∑ x,e*(α*P x+β*Q x))+e*(∑ x,(P x+Q x)) := by
      apply add_le_add hErr
      apply mul_le_mul_of_nonneg_left _ he
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _=>
        effective_proxy_full_covariance_abs μ (ν x) t s)
    _ ≤ _ := by
      have H : (∑ x,e*(α*P x+β*Q x))≤(7*e)*(∑ x,(P x+Q x)) := by
        rw [mul_sum]
        exact sum_le_sum fun x _=>
          (mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_right hα (hp x))
              (mul_le_mul_of_nonneg_right hβ (hq x))) he).trans_eq (by ring)
      exact (add_le_add_right H _).trans_eq (by ring)

#print axioms effective_proxy_mixed_positive_fibre
end
end JSP960.TrueFourCycle
