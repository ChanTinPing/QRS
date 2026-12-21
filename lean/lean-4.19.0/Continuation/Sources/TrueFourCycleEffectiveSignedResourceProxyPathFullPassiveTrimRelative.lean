module

public import TrueFourCycleEffectiveSignedResourceProxyPathFullPassiveRebase
public import TrueFourCycleEffectiveSignedResourceProxyPathOverlapTrimRelative
public import TrueFourCycleEffectiveSignedResourceProxyPathPassiveRebase
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open scoped Classical BigOperators
noncomputable section

/-- The full tapered signed probe comparison keeps one common
positive overlap bill. -/
theorem effective_proxy_full_word_rebase_relative {L : ℕ}
    (μ : Fin L→Measure ℝ) [∀ j,IsProbabilityMeasure (μ j)]
    (hMark : ∀ᵐ x ∂Measure.pi μ,∀ j,x j∈Icc (0:ℝ) 1)
    (a b : EffectivePathLifeKey L→Measure ℝ)
    [∀ j,IsProbabilityMeasure (a j)] [∀ j,IsProbabilityMeasure (b j)]
    {t s δ : ℝ} (ht : t∈Icc (0:ℝ) 1) (hs : s∈Icc (0:ℝ) 1) (hδ : 0≤δ)
    (hRel : ∀ i z,z∈Icc (0:ℝ) 1 →
      |offLifetimeTail (a i) z-offLifetimeTail (b i) z|≤δ*offLifetimeTail (b i) z)
    (hPow : (1+δ)^(Fintype.card (EffectivePathLifeKey L))≤2) :
    let C := Fintype.card (EffectivePathLifeKey L)
    |effectiveProxyPathCovariance μ a t s-effectiveProxyPathCovariance μ b t s|≤
      (2*(C:ℝ)*δ*(1+δ)+2*δ)*effectiveProxyPositiveMainBill μ b t s +
      ((2*(C:ℝ)*δ)*(2+2*(C:ℝ)*δ))*effectiveProxyIndepOverlapBill μ b t s := by
  intro C
  rw [effective_proxy_path_covariance_sectors_exact μ a,effective_proxy_path_covariance_sectors_exact μ b]
  let A := effectiveProxySignedMainSector μ a t s
  let B := effectiveProxySignedMainSector μ b t s
  let R := effectiveProxySignedIndepOverlap μ a t s
  let S := effectiveProxySignedIndepOverlap μ b t s
  change |(A-R)-(B-S)|≤_
  rw [show (A-R)-(B-S)=(A-B)-(R-S) by ring]
  have hI : |R-S|≤((2*(C:ℝ)*δ)*(2+2*(C:ℝ)*δ))*effectiveProxyIndepOverlapBill μ b t s :=
    effective_proxy_indep_overlap_trim_relative μ hMark a b ht hs hδ hRel hPow
  exact ((abs_sub _ _).trans (add_le_add
    (effective_proxy_signed_main_integrated_rebase μ hMark a b ht hs hδ hRel hPow) hI)).trans_eq (by ring)

/-- The passive root is then restored at its own horizon, with no
additive lost overlap on the trimmed law. -/
theorem effective_proxy_full_word_passive_rebase_relative {L : ℕ}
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
    let ε := 2*(C:ℝ)*δ
    |x*effectiveProxyPathCovariance μ a t s-y*effectiveProxyPathCovariance μ b t s|≤
      y*(((1+δ)*K+δ)*effectiveProxyPositiveMainBill μ b t s+
        ((1+δ)*(ε*(2+ε))+δ)*effectiveProxyIndepOverlapBill μ b t s) := by
  intro C K ε
  let J := effectiveProxyPositiveMainBill μ b t s
  let I' := effectiveProxyIndepOverlapBill μ b t s
  let A := effectiveProxyPathCovariance μ a t s
  let B := effectiveProxyPathCovariance μ b t s
  have hA : |A-B|≤K*J+(ε*(2+ε))*I' := effective_proxy_full_word_rebase_relative μ hMark a b ht hs hδ hRel hPow
  have hB : |B|≤J+I' := effective_proxy_full_covariance_abs μ b t s
  have hX : x≤(1+δ)*y := by linarith only [(abs_le.mp hTail).2]
  change |x*A-y*B|≤y*(((1+δ)*K+δ)*J+((1+δ)*(ε*(2+ε))+δ)*I')
  calc
    _=|x*(A-B)+(x-y)*B| := by congr 1;ring
    _≤x*|A-B|+|x-y| *|B| := by
      simpa only [abs_mul,abs_of_nonneg hx] using abs_add_le (x*(A-B)) ((x-y)*B)
    _≤((1+δ)*y)*(K*J+(ε*(2+ε))*I')+(δ*y)*(J+I') := add_le_add
      (mul_le_mul hX hA (abs_nonneg _) (by positivity))
      (mul_le_mul hTail hB (abs_nonneg _) (by positivity))
    _=_ := by ring

#print axioms effective_proxy_full_word_passive_rebase_relative
end
end JSP960.TrueFourCycle
