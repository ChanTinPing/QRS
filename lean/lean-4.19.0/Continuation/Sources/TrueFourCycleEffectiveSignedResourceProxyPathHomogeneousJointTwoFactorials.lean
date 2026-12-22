module

public import TrueFourCycleEffectiveSignedResourceProxyPathHomogeneousJointFactorial
public import TrueFourCycleEffectiveSignedResourceProxyPathWeightedDisjointOrders
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival.OffPathTiming JSP960.BookSingleSurvival.PreparedCalibration
open scoped Classical BigOperators ENNReal
noncomputable section

set_option maxHeartbeats 9000000 in
/-- Homogeneous joint probe retains both independent orders once the
right side drops its one shared central clock, if present. The
weighted sample coordinates are still exactly the L physical marks. -/
theorem effective_proxy_homogeneous_joint_two_factorials
    {L k l : ℕ} (hCover : L≤k+l) (hk : k≤L)
    {D q₀ : ℝ} (hD : 0<D) (hq₀ : 0≤q₀) (hq₁ : q₀≤1)
    (hLower : ∀ a∈Icc (0:ℝ) 1,q₀≤offLifetimeTail (effectiveProxyHomogeneousLife D) a)
    (t s : ℝ) :
    let μ := fun _ : Fin L=>clockMeasure
    let ν := fun _ : EffectivePathLifeKey L=>effectiveProxyHomogeneousLife D
    q₀*effectiveProxyProbeProbability μ ν k l t s≤
      (paidWindowMass D 1)^L*((k.factorial:ℝ)⁻¹*((L-k).factorial:ℝ)⁻¹) := by
  classical
  intro μ ν
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let : ∀ i,IsProbabilityMeasure (μ i) := fun _=>by unfold μ;infer_instance
  let : ∀ i,IsProbabilityMeasure (ν i) := fun _=>by unfold ν;infer_instance
  let W (m : Fin L→ℝ) := effectiveJointMarkWeight ν k l t s m
  let w (m : Fin L→ℝ) := ∏ j,weightENN D (m j)
  let Z := ENNReal.ofReal (paidWindowMass D 1)^L*
    ((k.factorial:ℝ≥0∞)⁻¹*((L-k).factorial:ℝ≥0∞)⁻¹)
  have hM : ∀ᵐ m ∂Measure.pi μ,∀ j,m j∈Icc (0:ℝ) 1 :=
    (iid_clock_coordinates_unit (I:=Fin L)).mono (fun _ H j=>⟨(H j).1.le,(H j).2⟩)
  have hdom (m : Fin L→ℝ) (hm : ∀ j,m j∈Icc (0:ℝ) 1) :
      ENNReal.ofReal (q₀*W m) ≤ if EffectiveOrderedMarkPrefix m k t ∧
        EffectiveOrderedMarkPrefix (fun i=>m i.rev) l s then w m else 0 := by
    have h := ENNReal.ofReal_le_ofReal (effective_proxy_homogeneous_joint_product_bound
      hCover (effectiveProxyHomogeneousLife D) m t s q₀ hq₀ (fun j=>hLower _ (hm j)) hq₁)
    by_cases H : EffectiveOrderedMarkPrefix m k t ∧
        EffectiveOrderedMarkPrefix (fun i=>m i.rev) l s
    · simp only [ite_eq_left H] at h ⊢
      refine h.trans_eq ?_
      rw [ENNReal.ofReal_prod_of_nonneg (fun j _=>sq_nonneg _)]
      apply prod_congr rfl
      intro j _
      rw [effective_proxy_homogeneous_life_tail_sq_weight hD (hm j).1]
      rfl
    · simpa only [ite_eq_right H,ENNReal.ofReal_zero] using h
  have hInt := effective_proxy_joint_mark_weight_integrable k l μ ν t s
  have hF : ∀ᵐ m ∂Measure.pi μ,0≤q₀*W m :=
    Filter.Eventually.of_forall fun m=>mul_nonneg hq₀
      (effective_joint_mark_weight_bounds ν k l t s m).1
  have hL : (∫⁻ m,ENNReal.ofReal (q₀*W m) ∂Measure.pi μ)≤Z := by
    let A : Set (Fin L→ℝ) :=
      {m | EffectiveOrderedMarkPrefix m k t ∧
        EffectiveOrderedMarkPrefix (fun i=>m i.rev) (L-k) s}
    have hA : MeasurableSet A := (effective_ordered_prefix_measurable k t).inter
      (effective_ordered_reflected_prefix_measurable (L-k) s)
    have hG : (∫⁻ m,ENNReal.ofReal (q₀*W m) ∂Measure.pi μ)≤
        ∫⁻ m,A.indicator w m ∂Measure.pi μ := by
      apply lintegral_mono_ae
      filter_upwards [hM] with m hm
      refine (hdom m hm).trans ?_
      split
      · rename_i H
        have hAc : m∈A := ⟨H.1,effective_ordered_mark_prefix_mono (by omega) H.2⟩
        rw [indicator_of_mem hAc]
      · exact zero_le
    refine hG.trans ?_
    rw [lintegral_indicator hA]
    exact effective_proxy_weighted_disjoint_orders hk D t s hD
  have hPos : 0≤paidWindowMass D 1 := by
    unfold paidWindowMass
    exact div_nonneg (Real.log_nonneg (by nlinarith)) (by positivity)
  have hFin : Z≠⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by positivity))
      (ENNReal.inv_ne_top.mpr (by positivity)))
  have hR := ENNReal.toReal_mono hFin hL
  rw [←ofReal_integral_eq_lintegral_ofReal (hInt.const_mul q₀) hF,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hF),integral_const_mul] at hR
  unfold effectiveProxyProbeProbability
  rw [effective_probe_joint_probability_integral]
  simpa only [W,Z,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,ENNReal.toReal_ofReal hPos,div_eq_mul_inv] using hR

#print axioms effective_proxy_homogeneous_joint_two_factorials
end
end JSP960.TrueFourCycle
