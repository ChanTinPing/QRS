module

public import TrueFourCycleEffectiveSignedResourceProxyPathHomogeneousMarginalProduct
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival.OffPathTiming JSP960.BookSingleSurvival.PreparedCalibration
open scoped Classical BigOperators ENNReal
noncomputable section

set_option maxHeartbeats 9500000 in
/-- One independent marginal pays exactly k clock densities and
k! in either orientation. The other L-k coordinates are integrated
out using the true injected product marginal. -/
theorem effective_proxy_homogeneous_marginal_factorial_integral
    {L k : ℕ} (hk : k≤L) {D : ℝ} (hD : 0<D)
    (r : Fin L≃Fin L) (t : ℝ) :
    let μ := Measure.pi (fun _ : Fin L=>clockMeasure)
    let ν := fun _ : EffectivePathLifeKey L=>effectiveProxyHomogeneousLife D
    (∫ m,effectiveLeftMarkWeight ν k t (fun j=>m (r j)) ∂μ)≤
      (paidWindowMass D 1)^k/(k.factorial:ℝ) := by
  classical
  intro μ ν
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let : ∀ i,IsProbabilityMeasure (ν i) := fun _=>by unfold ν;infer_instance
  let e : Fin k↪Fin L := ⟨fun j=>⟨j.val,j.isLt.trans_le hk⟩,
    fun _ _ h=>Fin.ext (congrArg (@Fin.val L) h)⟩
  let f (x : Fin L→ℝ) (j : Fin k) : ℝ := x (r (e j))
  let A : Set (Fin k→ℝ) := {z | EffectiveOrderedMarkPrefix z k t}
  let w (x : Fin k→ℝ) := ∏ j,weightENN D (x j)
  let W (m : Fin L→ℝ) := effectiveLeftMarkWeight ν k t (fun j=>m (r j))
  let Z := ENNReal.ofReal (paidWindowMass D 1)^k*(k.factorial:ℝ≥0∞)⁻¹
  have hA : MeasurableSet A := effective_ordered_prefix_measurable k t
  have hw : Measurable w := Finset.measurable_prod _ fun i _=>
    (weightENN_measurable D).comp (measurable_pi_apply i)
  have hf : MeasurePreserving f μ (Measure.pi (fun _ : Fin k=>clockMeasure)) :=
    JSP960.BookJointSurvival.FirstRead.clock_marginal_embedding clockMeasure (e.trans r.toEmbedding)
  have hOrder (m : Fin L→ℝ) :
      EffectiveOrderedMarkPrefix (fun j=>m (r j)) k t ↔ f m∈A := by
    constructor
    · intro h
      change EffectiveOrderedMarkPrefix (f m) k t
      exact ⟨fun j hj=>h.1 (e j) hj,fun i j hij hj=>h.2 (e i) (e j) hij hj⟩
    · intro h
      change EffectiveOrderedMarkPrefix (f m) k t at h
      constructor
      · intro j hj
        let j' : Fin k := ⟨j.val,hj⟩
        exact h.1 j' hj
      · intro i j hij hj
        let i' : Fin k := ⟨i.val,hij.trans hj⟩
        let j' : Fin k := ⟨j.val,hj⟩
        exact h.2 i' j' hij hj
  have hProd (m : Fin L→ℝ) :
      (∏ j∈(univ : Finset (Fin L)).filter (fun j=>j.val<k),
        weightENN D (m (r j)))=w (f m) := by
    unfold w
    symm
    apply Finset.prod_bij (fun j _=>e j)
    · intro j _
      exact mem_filter.mpr ⟨mem_univ _,j.isLt⟩
    · intro a _ b _ h
      exact e.injective h
    · intro j hj
      exact ⟨⟨j.val,(mem_filter.mp hj).2⟩,mem_univ _,Fin.ext rfl⟩
    · intro j _
      rfl
  have hCmp : ∀ᵐ m ∂μ,ENNReal.ofReal (W m)≤A.indicator w (f m) := by
    have hM : ∀ᵐ m ∂μ,∀ j,0 ≤ m j :=
      (iid_clock_coordinates_unit (I:=Fin L)).mono (fun _ hm j=>(hm j).1.le)
    filter_upwards [hM] with m hm
    have H := ENNReal.ofReal_le_ofReal (effective_proxy_homogeneous_left_product_bound
      (effectiveProxyHomogeneousLife D) (fun j=>m (r j)) t (k:=k))
    by_cases ho : EffectiveOrderedMarkPrefix (fun j=>m (r j)) k t
    · rw [indicator_of_mem ((hOrder m).1 ho),←hProd]
      refine H.trans_eq ?_
      rw [ite_eq_left ho,ENNReal.ofReal_prod_of_nonneg (fun _ _=>sq_nonneg _)]
      apply prod_congr rfl
      intro j _
      rw [effective_proxy_homogeneous_life_tail_sq_weight hD (hm (r j))]
      rfl
    · rw [indicator_of_notMem (fun H=>(ho ((hOrder m).2 H)))]
      simpa only [ite_eq_right ho,ENNReal.ofReal_zero] using H
  have hW : Measurable W :=
    (effective_left_mark_weight_measurable ν k t).comp
      (Measurable.of_eval (fun i=>measurable_pi_apply (r i)))
  have hInt : Integrable W μ := by
    apply (integrable_const (μ:=μ) (1:ℝ)).mono' hW.aestronglyMeasurable
    filter_upwards [] with m
    have H := effective_left_mark_weight_bounds ν k t (fun j=>m (r j))
    simpa only [W,Real.norm_eq_abs,abs_of_nonneg H.1] using H.2
  have hAE : ∀ᵐ m ∂μ,0≤W m :=
    Filter.Eventually.of_forall fun m=>(effective_left_mark_weight_bounds ν k t (fun j=>m (r j))).1
  have hBound : (∫⁻ m,ENNReal.ofReal (W m) ∂μ)≤Z := by
    refine (lintegral_mono_ae hCmp).trans ?_
    rw [←lintegral_map (hw.indicator hA) hf.measurable,hf.map_eq,lintegral_indicator hA]
    exact (effective_proxy_weighted_prefix_both_directions (L:=k) le_rfl D t hD).1
  have hFin : Z≠⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.inv_ne_top.mpr (by positivity))
  have hR := ENNReal.toReal_mono hFin hBound
  rw [←ofReal_integral_eq_lintegral_ofReal hInt hAE,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hAE)] at hR
  have hPos : 0≤paidWindowMass D 1 := by
    unfold paidWindowMass
    exact div_nonneg (Real.log_nonneg (by nlinarith)) (by positivity)
  simpa only [W,Z,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,ENNReal.toReal_ofReal hPos,div_eq_mul_inv] using hR

#print axioms effective_proxy_homogeneous_marginal_factorial_integral
end
end JSP960.TrueFourCycle
