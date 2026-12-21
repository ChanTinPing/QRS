module

public import TrueFourCycleEffectiveSignedResourceProxyPathArmParamMeasurable
public import TrueFourCycleEffectiveSignedResourceProxyTetraHeterogeneousProjection
public import BookPrivateCavityUnitSupport
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory Finset intervalIntegral JSP960.BookPrivateCavity
open scoped BigOperators Interval Classical
noncomputable section

theorem effective_proxy_probe_prefix_cast_iff {L k : ℕ} (hk : k≤L) (m : Fin L→ℝ)
    (t : ℝ) :
    EffectiveOrderedMarkPrefix m k t ↔
    EffectiveOrderedMarkPrefix (fun i : Fin k=>m (i.castLE hk)) k t := by
  constructor
  · intro H
    exact ⟨fun i hi=>H.1 (i.castLE hk) hi,fun i j hij hj=>H.2
      (i.castLE hk) (j.castLE hk) hij hj⟩
  · rintro ⟨H₁,H₂⟩
    refine ⟨fun i hi=>?_,fun i j hij hj=>?_⟩
    · exact H₁ ⟨i.val,hi⟩ hi
    · exact H₂ ⟨i.val,hij.trans hj⟩ ⟨j.val,hj⟩ hij hj

theorem effective_proxy_uniform_arm_integrand_measurable {k : ℕ} (w : Fin k→ℝ→ℝ)
    (hM : ∀ i,Measurable (w i)) (a b : ℝ) :
    Measurable (fun x : Fin k→ℝ=>if EffectiveOrderedMarkWindow x k a b then ∏ i,w i (x i) else 0) :=
  Measurable.ite (effective_ordered_arm_window_measurable a b)
    (Finset.measurable_prod _ fun i _=>(hM i).comp (measurable_pi_apply i)) measurable_const

set_option maxHeartbeats 7000000 in
/-- One tensor factor of the independent-product covariance sector:
project exactly the k named clocks and integrate over the true
decreasing simplex. Unread marks do not enter the event. -/
theorem effective_proxy_left_probe_probability_arm {L k : ℕ} (hk : k≤L) (t : ℝ)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ e,IsProbabilityMeasure (ν e)] :
    (((Measure.pi (fun _ : Fin L=>clockMeasure)).prod (Measure.pi ν))
      (EffectiveLeftProbeEvent k t)).toReal =
      offLifetimeTail (ν (.inl 0)) t*effectiveUniformArmMass (effectiveSpokeLeftStep hk ν) 0 t := by
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let P := Measure.pi (fun _ : Fin L=>clockMeasure)
  let Q := Measure.pi (fun _ : Fin k=>clockMeasure)
  let e : Fin k ↪ Fin L :=
    ⟨fun j => j.castLE hk, fun _ _ h => Fin.ext (congrArg (fun j : Fin L => j.val) h)⟩
  let w := effectiveSpokeLeftStep hk ν
  let f := fun x : Fin k→ℝ=>if EffectiveOrderedMarkWindow x k 0 t then
      ∏ i,w i (x i) else 0
  let m₀ := offLifetimeTail (ν (.inl 0)) t
  have hMP : MeasurePreserving (fun x : Fin L→ℝ=>x ∘ e) P Q :=
    effective_heterogeneous_product_projection e _
  have hMeas : Measurable f :=
    effective_proxy_uniform_arm_integrand_measurable w
      (fun i=>(effective_offLifetimeTail_measurable _).mul (effective_offLifetimeTail_measurable _)) 0 t
  have hInt : (∫ z,f (z ∘ e) ∂P)=∫ x,f x ∂Q := by
    rw [←hMP.map_eq,integral_map hMP.measurable.aemeasurable hMeas.aestronglyMeasurable]
  rw [effective_probe_left_probability_integral]
  change (∫ z,effectiveLeftMarkWeight ν k t z ∂P)=m₀*(∫ x,f x ∂Q)
  rw [←hInt,←MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [iid_clock_coordinates_unit (I:=Fin L)] with z hz
  have hrs : EffectiveOrderedMarkPrefix z k t ↔ EffectiveOrderedMarkWindow (z ∘ e) k 0 t := by
    have H := effective_proxy_probe_prefix_cast_iff hk z t
    constructor
    · intro h
      exact ⟨H.mp h,fun i _=>(hz (e i)).1⟩
    · exact fun h=>H.mpr h.1
  unfold effectiveLeftMarkWeight f
  rw [effective_left_lifetime_product_by_steps,hrs,mul_ite,mul_zero]
  split
  · congr 1
    rw [effective_prefix_product_cast hk]
    rfl
  · rfl

#print axioms effective_proxy_left_probe_probability_arm
end
end JSP960.TrueFourCycle
