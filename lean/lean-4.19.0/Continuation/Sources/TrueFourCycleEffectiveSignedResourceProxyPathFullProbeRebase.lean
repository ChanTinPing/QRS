module

public import TrueFourCycleEffectiveSignedResourceProxyPathMainProbeRebase
public import TrueFourCycleEffectiveSignedResourceProxyPathSectorPacked
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open scoped Classical BigOperators
noncomputable section

def effectiveProxyIndepOverlapBill {L : ℕ} (μ : Fin L→Measure ℝ)
    (ν : EffectivePathLifeKey L→Measure ℝ) (t s : ℝ) : ℝ :=
  let P := (Measure.pi μ).prod (Measure.pi ν)
  ∑ k : Fin (L+1),∑ l : Fin (L+1),if L+1≤k.val+l.val then
    (P (EffectiveLeftProbeEvent k.val t)).toReal*
      (P (EffectiveRightProbeEvent l.val s)).toReal else 0

def effectiveProxySignedIndepOverlap {L : ℕ} (μ : Fin L→Measure ℝ)
    (ν : EffectivePathLifeKey L→Measure ℝ) (t s : ℝ) : ℝ :=
  let P := (Measure.pi μ).prod (Measure.pi ν)
  ∑ k : Fin (L+1),∑ l : Fin (L+1),if L+1≤k.val+l.val then
    (-1:ℝ)^(k.val+l.val)*(P (EffectiveLeftProbeEvent k.val t)).toReal*
      (P (EffectiveRightProbeEvent l.val s)).toReal else 0

def effectiveProxyPathCovariance {L : ℕ} (μ : Fin L→Measure ℝ)
    (ν : EffectivePathLifeKey L→Measure ℝ) (t s : ℝ) : ℝ :=
  let P := (Measure.pi μ).prod (Measure.pi ν)
  (∫ x,effectivePathLeftRead t x*effectivePathRightRead s x ∂P) -
    (∫ x,effectivePathLeftRead t x ∂P)*(∫ x,effectivePathRightRead s x ∂P)

theorem effective_proxy_path_covariance_sectors_exact {L : ℕ}
    (μ : Fin L→Measure ℝ) [∀ j,IsProbabilityMeasure (μ j)]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ j,IsProbabilityMeasure (ν j)]
    (t s : ℝ) :
    effectiveProxyPathCovariance μ ν t s =
      effectiveProxySignedMainSector μ ν t s-effectiveProxySignedIndepOverlap μ ν t s := by
  unfold effectiveProxyPathCovariance effectiveProxySignedMainSector
    effectiveProxySignedIndepOverlap effectiveProxyProbeProbability
  rw [effective_proxy_path_covariance_packed]; simp only [mul_assoc]

theorem effective_proxy_indep_overlap_abs {L : ℕ}
    (μ : Fin L→Measure ℝ) (ν : EffectivePathLifeKey L→Measure ℝ) (t s : ℝ) :
    |effectiveProxySignedIndepOverlap μ ν t s|≤effectiveProxyIndepOverlapBill μ ν t s := by
  unfold effectiveProxySignedIndepOverlap effectiveProxyIndepOverlapBill
  dsimp only
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _=>?_ )
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _=>?_ )
  by_cases h : L+1≤k.val+l.val
  · simp only [ite_eq_left h,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    simp only [abs_of_nonneg ENNReal.toReal_nonneg,le_refl]
  · simp only [ite_eq_right h,abs_zero,le_refl]

/-- Fixed physical word: preserve both signed main sectors and charge
independent duplicated overlap by its own positive bill on each law.
This is a one-word quantitative theorem, not yet a whole roster. -/
theorem effective_proxy_full_word_rebase {L : ℕ}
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
      effectiveProxyIndepOverlapBill μ a t s + effectiveProxyIndepOverlapBill μ b t s := by
  intro C
  rw [effective_proxy_path_covariance_sectors_exact μ a,effective_proxy_path_covariance_sectors_exact μ b]
  let A := effectiveProxySignedMainSector μ a t s
  let B := effectiveProxySignedMainSector μ b t s
  let R := effectiveProxySignedIndepOverlap μ a t s
  let S := effectiveProxySignedIndepOverlap μ b t s
  change |(A-R)-(B-S)|≤_
  rw [show (A-R)-(B-S)=(A-B)-(R-S) by ring]
  have hI : |R-S|≤effectiveProxyIndepOverlapBill μ a t s+effectiveProxyIndepOverlapBill μ b t s :=
    (abs_sub _ _).trans (add_le_add
      (effective_proxy_indep_overlap_abs μ a t s) (effective_proxy_indep_overlap_abs μ b t s))
  exact ((abs_sub _ _).trans (add_le_add
    (effective_proxy_signed_main_integrated_rebase μ hMark a b ht hs hδ hRel hPow) hI)).trans_eq (by ring)

#print axioms effective_proxy_full_word_rebase
end
end JSP960.TrueFourCycle
