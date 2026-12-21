module

public import TrueFourCycleEffectiveSignedResourceProxyPathSpokeIntegralRebase
public import TrueFourCycleEffectiveSignedResourceProxyPathMarkIntegralRebase
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open scoped Classical BigOperators
noncomputable section

def effectiveProxyProbeProbability {L : ℕ} (μ : Fin L→Measure ℝ)
    (ν : EffectivePathLifeKey L→Measure ℝ) (k l : ℕ) (t s : ℝ) : ℝ :=
  (((Measure.pi μ).prod (Measure.pi ν)) (EffectiveJointProbeEvent k l t s)).toReal

def effectiveProxySignedMainSector {L : ℕ} (μ : Fin L→Measure ℝ)
    (ν : EffectivePathLifeKey L→Measure ℝ) (t s : ℝ) : ℝ :=
  (-1:ℝ)^L*(∑ k : Fin (L+1),∫ x,
    effectiveVertexMeetingMarkKernel (show k.val+(L-k.val)=L by omega) ν t s x ∂Measure.pi μ) +
  (-1:ℝ)^(L+1)*(∑ j : Fin L,effectiveProxyProbeProbability μ ν (j.val+1) (j.rev.val+1) t s)

def effectiveProxyPositiveMainBill {L : ℕ} (μ : Fin L→Measure ℝ)
    (ν : EffectivePathLifeKey L→Measure ℝ) (t s : ℝ) : ℝ :=
  (∑ k : Fin (L+1),effectiveProxyProbeProbability μ ν k.val (L-k.val) t s) +
    ∑ j : Fin L,effectiveProxyProbeProbability μ ν (j.val+1) (j.rev.val+1) t s

/-- Rebase both signed main sectors simultaneously on one fixed
physical word and leave the independent overlap subtraction separate.
Every length cut is charged to an unbanned positive joint probe. -/
theorem effective_proxy_signed_main_integrated_rebase {L : ℕ}
    (μ : Fin L→Measure ℝ) [∀ j,IsProbabilityMeasure (μ j)]
    (hMark : ∀ᵐ x ∂Measure.pi μ,∀ j,x j∈Icc (0:ℝ) 1)
    (a b : EffectivePathLifeKey L→Measure ℝ)
    [∀ j,IsProbabilityMeasure (a j)] [∀ j,IsProbabilityMeasure (b j)]
    {t s δ : ℝ} (ht : t∈Icc (0:ℝ) 1) (hs : s∈Icc (0:ℝ) 1) (hδ : 0≤δ)
    (hRel : ∀ i z,z∈Icc (0:ℝ) 1 →
      |offLifetimeTail (a i) z-offLifetimeTail (b i) z|≤δ*offLifetimeTail (b i) z)
    (hPow : (1+δ)^(Fintype.card (EffectivePathLifeKey L))≤2) :
    let C := Fintype.card (EffectivePathLifeKey L)
    |effectiveProxySignedMainSector μ a t s-effectiveProxySignedMainSector μ b t s|≤
      (2*(C:ℝ)*δ*(1+δ)+2*δ)*effectiveProxyPositiveMainBill μ b t s := by
  intro C
  let K := 2*(C:ℝ)*δ*(1+δ)+2*δ
  let F (ν : EffectivePathLifeKey L→Measure ℝ) (k : Fin (L+1)) :=
    ∫ x,effectiveVertexMeetingMarkKernel (show k.val+(L-k.val)=L by omega) ν t s x
      ∂Measure.pi μ
  let G (ν : EffectivePathLifeKey L→Measure ℝ) (j : Fin L) :=
    effectiveProxyProbeProbability μ ν (j.val+1) (j.rev.val+1) t s
  let X (k : Fin (L+1)) := effectiveProxyProbeProbability μ b k.val (L-k.val) t s
  have hF (k : Fin (L+1)) : |F a k-F b k|≤K*X k := by
    let i : EffectivePathLifeKey L := .inl k
    let S := univ.erase i
    have hC : S.card≤C := by
      exact (Finset.card_le_card (erase_subset _ _)).trans_eq card_univ
    have hS : (1+δ)^S.card≤2 :=
      (pow_le_pow_right₀ (by linarith) hC).trans hPow
    have H := effective_proxy_integrated_spoke_relative_to_joint
      (show k.val+(L-k.val)=L by omega) μ hMark a b ht hs hδ hRel hS
    apply H.trans
    apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
    dsimp only [K]
    have hC' : (S.card:ℝ)≤(C:ℝ) := by exact_mod_cast hC
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC' (by norm_num)) hδ)
      (by positivity)) _
  have hG (j : Fin L) : |G a j-G b j|≤K*G b j := by
    have H := effective_proxy_joint_probe_integral_rebase
      (j.val+1) (j.rev.val+1) μ hMark a b ht hs hδ hRel hPow
    apply H.trans
    apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
    dsimp only [K]
    change 2 * (C:ℝ)*δ ≤ 2*(C:ℝ)*δ*(1+δ)+2*δ
    nlinarith only [hδ,mul_nonneg (show 0≤2*(C:ℝ)*δ by positivity) hδ]
  have hFsum : |(∑ k,F a k)-(∑ k,F b k)|≤K*(∑ k,X k) := by
    rw [←sum_sub_distrib,mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _=>hF k)
  have hGsum : |(∑ j,G a j)-(∑ j,G b j)|≤K*(∑ j,G b j) := by
    rw [←sum_sub_distrib,mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _=>hG j)
  change |((-1:ℝ)^L*(∑ k,F a k)+(-1:ℝ)^(L+1)*(∑ j,G a j)) -
    ((-1:ℝ)^L*(∑ k,F b k)+(-1:ℝ)^(L+1)*(∑ j,G b j))|≤
    K*((∑ k,X k)+(∑ j,G b j))
  calc
    _=|(-1:ℝ)^L*((∑ k,F a k)-(∑ k,F b k))+
        (-1:ℝ)^(L+1)*((∑ j,G a j)-(∑ j,G b j))| := by congr 1;ring
    _≤|(∑ k,F a k)-(∑ k,F b k)|+|(∑ j,G a j)-(∑ j,G b j)| := by
      simpa only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] using abs_add_le
        ((-1:ℝ)^L*((∑ k,F a k)-(∑ k,F b k)))
        ((-1:ℝ)^(L+1)*((∑ j,G a j)-(∑ j,G b j)))
    _≤K*((∑ k,X k)+(∑ j,G b j)) := by rw [mul_add];exact add_le_add hFsum hGsum

#print axioms effective_proxy_signed_main_integrated_rebase
end
end JSP960.TrueFourCycle
