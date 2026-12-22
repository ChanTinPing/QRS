module

public import TrueFourCycleEffectiveSignedResourceProxyPathMarginalTrimRelative
public import TrueFourCycleEffectiveSignedResourceProxyPathFullProbeRebase
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open scoped Classical BigOperators
noncomputable section

theorem effective_proxy_trim_two_probability_product
    {A a B b ε : ℝ} (ha : 0≤a) (_hb : 0≤b) (hB : 0≤B) (hε : 0≤ε)
    (h₁ : |A-a|≤ε*a) (h₂ : |B-b|≤ε*b) :
    |A*B-a*b|≤(ε*(2+ε))*(a*b) := by
  have hBB : B≤(1+ε)*b := by linarith only [(abs_le.mp h₂).2]
  calc
    _ = |(A-a)*B+a*(B-b)| := by congr 1; ring
    _ ≤ |A-a| * B + a * |B-b| := by
      simpa only [abs_mul,abs_of_nonneg hB,abs_of_nonneg ha] using
        (abs_add_le ((A-a)*B) (a*(B-b)))
    _ ≤ (ε*a)*((1+ε)*b)+a*(ε*b) :=
      add_le_add (mul_le_mul h₁ hBB hB (mul_nonneg hε ha))
        (mul_le_mul_of_nonneg_left h₂ ha)
    _ = _ := by ring

/-- The two independent marginal factors are transported on their
own exact clock sections before multiplying. The error is relative
to the one common positive overlap bill, not a sum of two unpaid
banned/unbanned overlap masses. -/
theorem effective_proxy_indep_overlap_trim_relative {L : ℕ}
    (μ : Fin L→Measure ℝ) [∀ j,IsProbabilityMeasure (μ j)]
    (hMark : ∀ᵐ x ∂Measure.pi μ,∀ j,x j∈Icc (0:ℝ) 1)
    (a b : EffectivePathLifeKey L→Measure ℝ)
    [∀ j,IsProbabilityMeasure (a j)] [∀ j,IsProbabilityMeasure (b j)]
    {t s δ : ℝ} (ht : t∈Icc (0:ℝ) 1) (hs : s∈Icc (0:ℝ) 1) (hδ : 0≤δ)
    (hRel : ∀ i z,z∈Icc (0:ℝ) 1 →
      |offLifetimeTail (a i) z-offLifetimeTail (b i) z|≤δ*offLifetimeTail (b i) z)
    (hPow : (1+δ)^(Fintype.card (EffectivePathLifeKey L))≤2) :
    let ε := 2*(Fintype.card (EffectivePathLifeKey L):ℝ)*δ
    |effectiveProxySignedIndepOverlap μ a t s-effectiveProxySignedIndepOverlap μ b t s|≤
      (ε*(2+ε))*effectiveProxyIndepOverlapBill μ b t s := by
  intro ε
  classical
  have hε : 0≤ε := by unfold ε; positivity
  unfold effectiveProxySignedIndepOverlap effectiveProxyIndepOverlapBill
  dsimp only
  rw [←sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _=>?_ )
  rw [←sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _=>?_ )
  by_cases h : (L + 1 : ℕ) ≤ i.val + j.val
  · simp only [ite_eq_left h]
    rw [show ∀ w A B a b : ℝ,w*A*B-w*a*b=w*(A*B-a*b) from by intros; ring]
    simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact effective_proxy_trim_two_probability_product ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg hε
      (effective_proxy_left_probe_integral_rebase i.val μ hMark a b ht hδ hRel hPow)
      (effective_proxy_right_probe_integral_rebase j.val μ hMark a b hs hδ hRel hPow)
  · simp [h]

#print axioms effective_proxy_indep_overlap_trim_relative
end
end JSP960.TrueFourCycle
