module

public import TrueFourCycleEffectiveSignedResourceProxyPathIndependentOverlapPositive
public import TrueFourCycleEffectiveSignedResourceProxyPathArmPhaseExact
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory Finset intervalIntegral JSP960.BookPrivateCavity
open scoped BigOperators Interval Classical
noncomputable section

set_option maxHeartbeats 5500000 in
/-- The duplicated overlap comes from a product of two independently
integrated arms. Transform both simplex clocks before doing any
support quotient. The copied overlap never becomes a shared mark. -/
theorem effective_proxy_duplicate_independent_phase_arms {L k l : ℕ}
    (hk : k≤L) (hl : l≤L)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ e,IsProbabilityMeasure (ν e)]
    (hν : ∀ e,Continuous (offLifetimeTail (ν e)))
    {D U V : ℝ} (hD : 0<D) (hU : 0≤U) (hV : 0≤V)
    (ht : effectiveLinkPhysicalTime D U≤1) (hs : effectiveLinkPhysicalTime D V≤1) :
    let t := effectiveLinkPhysicalTime D U
    let s := effectiveLinkPhysicalTime D V
    let P := (Measure.pi (fun _ : Fin L=>clockMeasure)).prod (Measure.pi ν)
    let WL := fun (j : Fin k) z=>effectiveLinkPhaseRate D z *
      effectiveSpokeLeftStep hk ν j (effectiveLinkPhysicalTime D z)
    let WR := fun (j : Fin l) z=>effectiveLinkPhaseRate D z *
      effectiveSpokeRightStep hl ν j (effectiveLinkPhysicalTime D z)
    (P (EffectiveLeftProbeEvent k t)).toReal*(P (EffectiveRightProbeEvent l s)).toReal =
      (offLifetimeTail (ν (.inl 0)) t*offLifetimeTail (ν (.inl (Fin.last L))) s) *
      (effectiveArmOrderedConvolution WL 0 U * effectiveArmOrderedConvolution WR 0 V) := by
  intro t s P WL WR
  let a := effectiveLinkPhysicalTime D
  let d := effectiveLinkPhaseRate D
  have hL (j : Fin k) : Continuous (effectiveSpokeLeftStep hk ν j) := by
    unfold effectiveSpokeLeftStep
    exact (hν _).mul (hν _)
  have hR (j : Fin l) : Continuous (effectiveSpokeRightStep hl ν j) := by
    unfold effectiveSpokeRightStep
    exact (hν _).mul (hν _)
  rw [effective_proxy_left_probe_probability_arm hk t ν,
    effective_proxy_right_probe_probability_arm hl s ν]
  rw [effective_uniform_arm_eq_ordered_convolution _ (fun j=>(hL j).measurable)
      (fun j t => by
        have hu := effective_proxy_left_step_unit hk ν j t
        rw [abs_of_nonneg hu.1]
        exact hu.2) le_rfl (effective_link_physical_time_nonneg hD hU) ht,
    effective_uniform_arm_eq_ordered_convolution _ (fun j=>(hR j).measurable)
      (fun j t => by
        have hu := effective_proxy_right_step_unit hl ν j t
        rw [abs_of_nonneg hu.1]
        exact hu.2) le_rfl (effective_link_physical_time_nonneg hD hV) hs]
  have hT (p : ℕ) (w : Fin p→ℝ→ℝ) (hw : ∀ j,Continuous (w j)) (x : ℝ) :
      effectiveArmOrderedConvolution w 0 (a x)=
        effectiveArmOrderedConvolution (fun j z=>d z*w j (a z)) 0 x := by
    have H := effective_proxy_arm_convolution_phase_exact hD w hw 0 x
    rw [effective_link_physical_time_zero D] at H
    exact H.trans (by
      apply congrArg (fun w'=>effectiveArmOrderedConvolution w' 0 x)
      funext j z
      unfold a d effectiveLinkPhaseRate
      exact mul_comm _ _)
  change _ * effectiveArmOrderedConvolution _ 0 (a U) *
    (_ * effectiveArmOrderedConvolution _ 0 (a V))=_
  rw [hT _ _ hL,hT _ _ hR]
  unfold WL WR d a
  ring

#print axioms effective_proxy_duplicate_independent_phase_arms
end
end JSP960.TrueFourCycle
