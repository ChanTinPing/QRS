module

public import TrueFourCycleEffectiveSignedResourceProxyPathIndependentArms
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory Finset intervalIntegral JSP960.BookPrivateCavity
open scoped BigOperators Interval Classical
noncomputable section

set_option maxHeartbeats 7000000 in
/-- One tensor factor of the independent-product covariance sector:
project exactly the k named clocks and integrate over the true
decreasing simplex. Unread marks do not enter the event. -/
theorem effective_proxy_right_probe_probability_arm {L k : ℕ} (hk : k≤L) (t : ℝ)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ e,IsProbabilityMeasure (ν e)] :
    (((Measure.pi (fun _ : Fin L=>clockMeasure)).prod (Measure.pi ν))
      (EffectiveRightProbeEvent k t)).toReal =
      offLifetimeTail (ν (.inl (Fin.last L))) t*effectiveUniformArmMass (effectiveSpokeRightStep hk ν) 0 t := by
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let P := Measure.pi (fun _ : Fin L=>clockMeasure)
  let Q := Measure.pi (fun _ : Fin k=>clockMeasure)
  let e : Fin k ↪ Fin L :=
    ⟨fun j => (j.castLE hk).rev, fun _ _ h => Fin.castLE_injective hk (Fin.rev_injective h)⟩
  let w := effectiveSpokeRightStep hk ν
  let f := fun x : Fin k→ℝ=>if EffectiveOrderedMarkWindow x k 0 t then
      ∏ i,w i (x i) else 0
  let m₀ := offLifetimeTail (ν (.inl (Fin.last L))) t
  have hMP : MeasurePreserving (fun x : Fin L→ℝ=>x ∘ e) P Q :=
    effective_heterogeneous_product_projection e _
  have hMeas : Measurable f :=
    effective_proxy_uniform_arm_integrand_measurable w
      (fun i=>(effective_offLifetimeTail_measurable _).mul (effective_offLifetimeTail_measurable _)) 0 t
  have hInt : (∫ z,f (z ∘ e) ∂P)=∫ x,f x ∂Q := by
    rw [←hMP.map_eq,integral_map hMP.measurable.aemeasurable hMeas.aestronglyMeasurable]
  rw [effective_probe_right_probability_integral]
  change (∫ z,effectiveRightMarkWeight ν k t z ∂P)=m₀*(∫ x,f x ∂Q)
  rw [←hInt,←MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [iid_clock_coordinates_unit (I:=Fin L)] with z hz
  have hrs : EffectiveOrderedMarkPrefix (fun i=>z i.rev) k t ↔ EffectiveOrderedMarkWindow (z ∘ e) k 0 t := by
    have H := effective_proxy_probe_prefix_cast_iff hk (fun i=>z i.rev) t
    constructor
    · intro h
      exact ⟨H.mp h,fun i _=>(hz (e i)).1⟩
    · exact fun h=>H.mpr h.1
  unfold effectiveRightMarkWeight f
  rw [effective_right_lifetime_product_by_steps,hrs,mul_ite,mul_zero]
  split
  · congr 1
    rw [effective_prefix_product_cast hk]
    rfl
  · rfl

#print axioms effective_proxy_right_probe_probability_arm
end
end JSP960.TrueFourCycle
