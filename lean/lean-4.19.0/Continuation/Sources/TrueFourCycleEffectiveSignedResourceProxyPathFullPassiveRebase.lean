module

public import TrueFourCycleEffectiveSignedResourceProxyPathFullProbeRebase
public import TrueFourCycleEffectiveSignedResourceProxyPathPassiveRebase
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open scoped Classical BigOperators
noncomputable section

theorem effective_proxy_signed_main_abs {L : ℕ}
    (μ : Fin L→Measure ℝ) [∀ j,IsProbabilityMeasure (μ j)]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ j,IsProbabilityMeasure (ν j)]
    (t s : ℝ) :
    |effectiveProxySignedMainSector μ ν t s|≤effectiveProxyPositiveMainBill μ ν t s := by
  unfold effectiveProxySignedMainSector effectiveProxyPositiveMainBill
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _=>
      effective_proxy_spoke_core_abs_le_joint (show k.val+(L-k.val)=L by omega) μ ν t s)
  · have hN : 0≤∑ j : Fin L,effectiveProxyProbeProbability μ ν (j.val+1) (j.rev.val+1) t s :=
      sum_nonneg fun j _=>ENNReal.toReal_nonneg
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg hN]

theorem effective_proxy_full_covariance_abs {L : ℕ}
    (μ : Fin L→Measure ℝ) [∀ j,IsProbabilityMeasure (μ j)]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ j,IsProbabilityMeasure (ν j)]
    (t s : ℝ) :
    |effectiveProxyPathCovariance μ ν t s|≤
      effectiveProxyPositiveMainBill μ ν t s+effectiveProxyIndepOverlapBill μ ν t s := by
  rw [effective_proxy_path_covariance_sectors_exact]
  exact (abs_sub _ _).trans (add_le_add
    (effective_proxy_signed_main_abs μ ν t s) (effective_proxy_indep_overlap_abs μ ν t s))

/-- The full active three-root cone score (or the surviving neutral
pair with closure factor one) can be compared at the level of a
single actual word. Positive independent bills remain explicit for
both laws, rather than being claimed relative signed terms. -/
theorem effective_proxy_full_word_passive_rebase {L : ℕ}
    (μ : Fin L→Measure ℝ) [∀ j,IsProbabilityMeasure (μ j)]
    (hMark : ∀ᵐ x ∂Measure.pi μ,∀ j,x j∈Icc (0:ℝ) 1)
    (a b : EffectivePathLifeKey L→Measure ℝ)
    [∀ j,IsProbabilityMeasure (a j)] [∀ j,IsProbabilityMeasure (b j)]
    {t s δ x y : ℝ} (ht : t∈Icc (0:ℝ) 1) (hs : s∈Icc (0:ℝ) 1) (hδ : 0≤δ)
    (hRel : ∀ i z,z∈Icc (0:ℝ) 1 →
      |offLifetimeTail (a i) z-offLifetimeTail (b i) z|≤δ*offLifetimeTail (b i) z)
    (hPow : (1+δ)^(Fintype.card (EffectivePathLifeKey L))≤2)
    (hx : 0≤x) (hy : 0≤y) (hTail : |x-y|≤δ*y) :
    let C := Fintype.card (EffectivePathLifeKey L)
    let K := 2*(C:ℝ)*δ*(1+δ)+2*δ
    |x*effectiveProxyPathCovariance μ a t s-y*effectiveProxyPathCovariance μ b t s|≤
      y*(((1+δ)*K+δ)*effectiveProxyPositiveMainBill μ b t s+
        (1+δ)*effectiveProxyIndepOverlapBill μ a t s+
        (1+2*δ)*effectiveProxyIndepOverlapBill μ b t s) := by
  intro C K
  let J := effectiveProxyPositiveMainBill μ b t s
  let I := effectiveProxyIndepOverlapBill μ a t s
  let I' := effectiveProxyIndepOverlapBill μ b t s
  let A := effectiveProxyPathCovariance μ a t s
  let B := effectiveProxyPathCovariance μ b t s
  have hA : |A-B|≤K*J+I+I' := effective_proxy_full_word_rebase μ hMark a b ht hs hδ hRel hPow
  have hB : |B|≤J+I' := effective_proxy_full_covariance_abs μ b t s
  have hX : x≤(1+δ)*y := by linarith only [(abs_le.mp hTail).2]
  change |x*A-y*B|≤y*(((1+δ)*K+δ)*J+(1+δ)*I+(1+2*δ)*I')
  calc
    _=|x*(A-B)+(x-y)*B| := by congr 1;ring
    _≤x*|A-B|+|x-y| *|B| := by
      simpa only [abs_mul,abs_of_nonneg hx] using abs_add_le (x*(A-B)) ((x-y)*B)
    _≤((1+δ)*y)*(K*J+I+I')+(δ*y)*(J+I') := add_le_add
      (mul_le_mul hX hA (abs_nonneg _) (by positivity))
      (mul_le_mul hTail hB (abs_nonneg _) (by positivity))
    _=_ := by ring

#print axioms effective_proxy_full_word_passive_rebase
end
end JSP960.TrueFourCycle
