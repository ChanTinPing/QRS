module

public import TrueFourCycleEffectiveFinitePathCovariance
public import TrueFourCycleEffectiveUsedPortTape
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset
open scoped BigOperators
noncomputable section

theorem effective_event_weight_measurable {X : Type*} [MeasurableSpace X]
    {S : Set X} (hS : MeasurableSet S) : Measurable (effectiveProbeEventWeight S) := by
  rw [effective_event_weight_indicator]
  exact measurable_const.indicator hS

theorem effective_left_read_measurable {L : ℕ} (t : ℝ) :
    Measurable (effectivePathLeftRead (L:=L) t) := by
  rw [funext (effective_path_left_read_signed t)]
  exact Finset.measurable_sum _ (fun k _=>measurable_const.mul
    (effective_event_weight_measurable (effective_left_probe_event_measurable k.val t)))

theorem effective_right_read_measurable {L : ℕ} (t : ℝ) :
    Measurable (effectivePathRightRead (L:=L) t) := by
  rw [funext (effective_path_right_read_signed t)]
  exact Finset.measurable_sum _ (fun k _=>measurable_const.mul
    (effective_event_weight_measurable (effective_right_probe_event_measurable k.val t)))

theorem effective_integral_under_measure_preserving {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {P : Measure X} {Q : Measure Y}
    {f : X→Y} (hf : MeasurePreserving f P Q) (G : Y→ℝ) (hG : Measurable G) :
    (∫ x,G (f x) ∂P)=∫ y,G y ∂Q := by
  rw [←hf.map_eq]
  symm
  exact integral_map hf.aemeasurable hG.aestronglyMeasurable

/-- Once an original routed tape has the independently measured named
marks and resource lifetimes, only a pathwise identification of its
two output bits is required. Integration introduces no further
approximation or conditioning. -/
theorem effective_mapped_path_covariance {X : Type*} [MeasurableSpace X] (Q : Measure X) {L : ℕ}
    (μ : Fin L→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)] (t s : ℝ)
    (pack : X→EffectiveProbeTape L)
    (hpack : MeasurePreserving pack Q ((Measure.pi μ).prod (Measure.pi ν)))
    (F G : X→ℝ)
    (hF : ∀ᵐ x ∂Q,F x=effectivePathLeftRead t (pack x))
    (hG : ∀ᵐ x ∂Q,G x=effectivePathRightRead s (pack x)) :
    let P := (Measure.pi μ).prod (Measure.pi ν)
    (∫ x,F x*G x ∂Q)-(∫ x,F x ∂Q)*(∫ x,G x ∂Q) =
      ∑ k : Fin (L+1),∑ l : Fin (L+1),((-1:ℝ)^k.val*(-1:ℝ)^l.val)*
        ((P (EffectiveJointProbeEvent k.val l.val t s)).toReal -
          (P (EffectiveLeftProbeEvent k.val t)).toReal*(P (EffectiveRightProbeEvent l.val s)).toReal) := by
  dsimp only
  have hFG : (fun x=>F x*G x) =ᵐ[Q]
      (fun x=>effectivePathLeftRead t (pack x)*effectivePathRightRead s (pack x)) := by
    filter_upwards [hF,hG] with x f g
    rw [f,g]
  rw [integral_congr_ae hFG,integral_congr_ae hF,integral_congr_ae hG]
  rw [effective_integral_under_measure_preserving hpack
      (fun z => effectivePathLeftRead t z * effectivePathRightRead s z)
      ((effective_left_read_measurable t).mul (effective_right_read_measurable s)),
    effective_integral_under_measure_preserving hpack _ (effective_left_read_measurable t),
    effective_integral_under_measure_preserving hpack _ (effective_right_read_measurable s)]
  exact effective_finite_path_covariance_expansion t s μ ν

#print axioms effective_mapped_path_covariance
end
end JSP960.TrueFourCycle
