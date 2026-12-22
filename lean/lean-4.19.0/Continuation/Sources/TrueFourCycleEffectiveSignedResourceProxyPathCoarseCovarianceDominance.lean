module

public import TrueFourCycleEffectiveSignedResourceProxyPathCoarseProbeDominance
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open scoped Classical BigOperators
noncomputable section

private theorem effective_proxy_coarse_integral_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f g : α→ℝ) (C : ℝ)
    (hf : Measurable f) (hg : Measurable g)
    (hfB : ∀ x,f x∈Icc (0:ℝ) 1) (hgB : ∀ x,g x∈Icc (0:ℝ) 1)
    (h : ∀ᵐ x ∂μ,f x≤C*g x) :
    (∫ x,f x ∂μ)≤C*(∫ x,g x ∂μ) := by
  have hI (F : α→ℝ) (hF : Measurable F) (hB : ∀ x,F x∈Icc (0:ℝ) 1) :
      Integrable F μ := by
    apply (integrable_const (μ:=μ) (1:ℝ)).mono' hF.aestronglyMeasurable
    filter_upwards [] with x
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hB x).1] using (hB x).2
  rw [←integral_const_mul]
  exact integral_mono_ae (hI f hf hfB) ((hI g hg hgB).const_mul C) h

/-- Quantitative coarse domination for all non-disjoint probe
sectors, with the actual two clocks maintained on the joint side.
The exponent doubles only for the independent duplicated bill. -/
theorem effective_proxy_coarse_positive_bills_dominance
    {L : ℕ} (μ : Fin L→Measure ℝ) [∀ j,IsProbabilityMeasure (μ j)]
    (a b : EffectivePathLifeKey L→Measure ℝ)
    [∀ i,IsProbabilityMeasure (a i)] [∀ i,IsProbabilityMeasure (b i)]
    {B : ℝ} (hB : 1≤B)
    (h : ∀ i x,x∈Icc (0:ℝ) 1 → offLifetimeTail (a i) x≤B*offLifetimeTail (b i) x)
    (hM : ∀ᵐ m ∂Measure.pi μ,∀ j,m j∈Icc (0:ℝ) 1)
    {t s : ℝ} (ht : t∈Icc (0:ℝ) 1) (hs : s∈Icc (0:ℝ) 1) :
    let C := B^(Fintype.card (EffectivePathLifeKey L))
    effectiveProxyPositiveMainBill μ a t s+effectiveProxyIndepOverlapBill μ a t s≤
      C*effectiveProxyPositiveMainBill μ b t s+C^2*effectiveProxyIndepOverlapBill μ b t s := by
  classical
  intro C
  let P (ν : EffectivePathLifeKey L→Measure ℝ) := (Measure.pi μ).prod (Measure.pi ν)
  have hL (k : ℕ) :
      ((P a) (EffectiveLeftProbeEvent k t)).toReal≤
      C*((P b) (EffectiveLeftProbeEvent k t)).toReal := by
    unfold P
    rw [effective_probe_left_probability_integral,effective_probe_left_probability_integral]
    apply effective_proxy_coarse_integral_bound _ _ _ C
      (effective_left_mark_weight_measurable a k t) (effective_left_mark_weight_measurable b k t)
      (effective_left_mark_weight_bounds a k t) (effective_left_mark_weight_bounds b k t)
    filter_upwards [hM] with m hm
    exact (effective_proxy_coarse_probe_weight_dominance a b hB h m hm ht hs k 0).1
  have hR (l : ℕ) :
      ((P a) (EffectiveRightProbeEvent l s)).toReal≤
      C*((P b) (EffectiveRightProbeEvent l s)).toReal := by
    unfold P
    rw [effective_probe_right_probability_integral,effective_probe_right_probability_integral]
    apply effective_proxy_coarse_integral_bound _ _ _ C
      (effective_right_mark_weight_measurable a l s) (effective_right_mark_weight_measurable b l s)
      (effective_right_mark_weight_bounds a l s) (effective_right_mark_weight_bounds b l s)
    filter_upwards [hM] with m hm
    exact (effective_proxy_coarse_probe_weight_dominance a b hB h m hm ht hs 0 l).2.1
  have hJ (k l : ℕ) :
      effectiveProxyProbeProbability μ a k l t s≤C*effectiveProxyProbeProbability μ b k l t s := by
    unfold effectiveProxyProbeProbability
    rw [effective_probe_joint_probability_integral,effective_probe_joint_probability_integral]
    apply effective_proxy_coarse_integral_bound _ _ _ C
      (effective_joint_mark_weight_measurable a k l t s) (effective_joint_mark_weight_measurable b k l t s)
      (effective_joint_mark_weight_bounds a k l t s) (effective_joint_mark_weight_bounds b k l t s)
    filter_upwards [hM] with m hm
    exact (effective_proxy_coarse_probe_weight_dominance a b hB h m hm ht hs k l).2.2
  have hMain : effectiveProxyPositiveMainBill μ a t s≤C*effectiveProxyPositiveMainBill μ b t s := by
    unfold effectiveProxyPositiveMainBill
    rw [mul_add,mul_sum,mul_sum]
    exact add_le_add (sum_le_sum fun k _=>hJ k.val (L-k.val))
      (sum_le_sum fun j _=>hJ (j.val+1) (j.rev.val+1))
  have hDup : effectiveProxyIndepOverlapBill μ a t s≤C^2*effectiveProxyIndepOverlapBill μ b t s := by
    unfold effectiveProxyIndepOverlapBill
    dsimp only
    simp only [mul_sum]
    apply sum_le_sum
    intro k _
    apply sum_le_sum
    intro l _
    by_cases hk : L+1≤k.val+l.val
    · simp only [ite_eq_left hk]
      have hC : 0≤C := by unfold C; positivity
      have hQ := mul_le_mul (hL k.val) (hR l.val) ENNReal.toReal_nonneg
        (mul_nonneg hC ENNReal.toReal_nonneg)
      exact hQ.trans_eq (by ring)
    · simp [hk]
  exact add_le_add hMain hDup

theorem effective_proxy_coarse_covariance_positive_dominance
    {L : ℕ} (μ : Fin L→Measure ℝ) [∀ j,IsProbabilityMeasure (μ j)]
    (a b : EffectivePathLifeKey L→Measure ℝ)
    [∀ i,IsProbabilityMeasure (a i)] [∀ i,IsProbabilityMeasure (b i)]
    {B : ℝ} (hB : 1≤B)
    (h : ∀ i x,x∈Icc (0:ℝ) 1 → offLifetimeTail (a i) x≤B*offLifetimeTail (b i) x)
    (hM : ∀ᵐ m ∂Measure.pi μ,∀ j,m j∈Icc (0:ℝ) 1)
    {t s : ℝ} (ht : t∈Icc (0:ℝ) 1) (hs : s∈Icc (0:ℝ) 1) :
    let C := B^(Fintype.card (EffectivePathLifeKey L))
    |effectiveProxyPathCovariance μ a t s| ≤
      C*effectiveProxyPositiveMainBill μ b t s+C^2*effectiveProxyIndepOverlapBill μ b t s :=
  (effective_proxy_full_covariance_abs μ a t s).trans
    (effective_proxy_coarse_positive_bills_dominance μ a b hB h hM ht hs)

#print axioms effective_proxy_coarse_covariance_positive_dominance
end
end JSP960.TrueFourCycle
