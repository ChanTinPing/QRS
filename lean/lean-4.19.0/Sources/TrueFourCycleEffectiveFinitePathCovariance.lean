module

public import TrueFourCycleEffectiveSignedEventCovariance
public import TrueFourCycleEffectiveProbeDisjoint
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset
open scoped BigOperators
noncomputable section

def SeparatedEffectivePath.ofProbeTape {L : ℕ} (x : EffectiveProbeTape L) :
    SeparatedEffectivePath L where
  spokeDeaths i := x.2 (.inl i)
  sideDeaths i := x.2 (.inr i)
  factorMarks := x.1

theorem effective_of_probe_tape_inverse {L : ℕ} (x : EffectiveProbeTape L) :
    (SeparatedEffectivePath.ofProbeTape x).probeTape=x := by
  apply Prod.ext
  · rfl
  · funext i; cases i <;> rfl

def effectivePathLeftRead {L : ℕ} (t : ℝ) (x : EffectiveProbeTape L) : ℝ :=
  let P := SeparatedEffectivePath.ofProbeTape x
  pathBoolWeight (effectivePathEndpoint (P.spokeDeaths 0) P.leftSteps t)

def effectivePathRightRead {L : ℕ} (s : ℝ) (x : EffectiveProbeTape L) : ℝ :=
  let P := SeparatedEffectivePath.ofProbeTape x
  pathBoolWeight (effectivePathEndpoint (P.spokeDeaths (Fin.last L)) P.rightSteps s)

theorem effective_path_left_read_signed {L : ℕ} (t : ℝ) (x : EffectiveProbeTape L) :
    effectivePathLeftRead t x =
      ∑ k : Fin (L+1),(-1:ℝ)^k.val*effectiveProbeEventWeight (EffectiveLeftProbeEvent k.val t) x := by
  have H := effective_left_endpoint_signed_event_expansion (SeparatedEffectivePath.ofProbeTape x) t
  simpa only [effectivePathLeftRead,effective_of_probe_tape_inverse] using H

theorem effective_path_right_read_signed {L : ℕ} (t : ℝ) (x : EffectiveProbeTape L) :
    effectivePathRightRead t x =
      ∑ k : Fin (L+1),(-1:ℝ)^k.val*effectiveProbeEventWeight (EffectiveRightProbeEvent k.val t) x := by
  have H := effective_right_endpoint_signed_event_expansion (SeparatedEffectivePath.ofProbeTape x) t
  simpa only [effectivePathRightRead,effective_of_probe_tape_inverse] using H

theorem effective_joint_probe_event_inter {L : ℕ} (k l : ℕ) (t s : ℝ) :
    (EffectiveJointProbeEvent (L:=L) k l t s) =
      (EffectiveLeftProbeEvent k t) ∩ (EffectiveRightProbeEvent l s) := by
  ext x
  simp [EffectiveJointProbeEvent,EffectiveLeftProbeEvent,EffectiveRightProbeEvent,forall_and]
  tauto

/-- Finite effective endpoint covariance is exactly the signed sum of
literal probe covariances. The four concrete sector laws plug directly
into its right-hand side, even at unequal root horizons. -/
theorem effective_finite_path_covariance_expansion {L : ℕ} (t s : ℝ)
    (μ : Fin L→Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] :
    let P := (Measure.pi μ).prod (Measure.pi ν)
    (∫ x,effectivePathLeftRead t x*effectivePathRightRead s x ∂P) -
      (∫ x,effectivePathLeftRead t x ∂P)*(∫ x,effectivePathRightRead s x ∂P) =
      ∑ k : Fin (L+1),∑ l : Fin (L+1),((-1:ℝ)^k.val*(-1:ℝ)^l.val)*
        ((P (EffectiveJointProbeEvent k.val l.val t s)).toReal -
          (P (EffectiveLeftProbeEvent k.val t)).toReal*(P (EffectiveRightProbeEvent l.val s)).toReal) := by
  dsimp only
  simp_rw [effective_path_left_read_signed,effective_path_right_read_signed]
  simp_rw [effective_joint_probe_event_inter]
  exact effective_signed_event_covariance _ _ _
    (fun k : Fin (L+1)=>effective_left_probe_event_measurable k.val t)
    (fun l : Fin (L+1)=>effective_right_probe_event_measurable l.val s)
    (fun k : Fin (L+1)=>(-1:ℝ)^k.val) (fun l : Fin (L+1)=>(-1:ℝ)^l.val)

#print axioms effective_finite_path_covariance_expansion
end
end JSP960.TrueFourCycle
