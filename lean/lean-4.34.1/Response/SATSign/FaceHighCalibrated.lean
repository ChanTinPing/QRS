module

public import Response.SATSign.FaceHighReadback
@[expose] public section

namespace Response.SATSign
open MeasureTheory Set Finset
open Response.ER (UnitInterval Law)
open Response.SAT

/-- The ordinary one-arm calibration also holds for measurable readouts,
not just for the continuous tests used to define calibrated laws. -/
theorem highCalibrated_weighted_projection {ρ : Law} {Γ : ChannelLaw} (h : Calibrated ρ Γ)
    {g : UnitInterval→ℝ} (hg : Measurable g) :
    (∫ u:Input,u.2.val*g u.1 ∂Γ.toMeasure)=(∫ u:UnitInterval,u.val*g u ∂ρ.toMeasure) := by
  have hF : Measurable (fun u:Input=>u.2.val) := measurable_subtypeVal.comp measurable_snd
  have hS : Measurable (fun u:UnitInterval=>u.val) := measurable_subtypeVal
  have inst₁ : IsFiniteMeasure (byWeight Γ.toMeasure (fun u:Input=>u.2.val)) :=
    isFiniteMeasure_withDensity_ofReal (compact_int (continuous_subtypeVal.comp continuous_snd)).2
  have inst₂ : IsFiniteMeasure (byWeight ρ.toMeasure (fun u:UnitInterval=>u.val)) :=
    isFiniteMeasure_withDensity_ofReal (compact_int continuous_subtypeVal).2
  have hLaw : (byWeight Γ.toMeasure (fun u:Input=>u.2.val)).map Prod.fst=
      byWeight ρ.toMeasure (fun u:UnitInterval=>u.val) := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    have hf : Continuous (fun u : UnitInterval=>f u) := f.continuous
    rw [integral_map_of_stronglyMeasurable measurable_fst hf.stronglyMeasurable,
      weighted _ hF (fun u=>u.2.property.1),weighted _ hS (fun u=>u.property.1)]
    exact (h _ f.continuous).2
  have hgLaw := congrArg (fun L : Measure UnitInterval => ∫ u,g u ∂L) hLaw
  rw [integral_map_of_stronglyMeasurable measurable_fst hg.stronglyMeasurable,
      weighted _ hF (fun u=>u.2.property.1),weighted _ hS (fun u=>u.property.1)] at hgLaw
  exact hgLaw

/-- Reduce the normalized full arm's reference read to the literal
un-tilted prior. The factor `mass` is restored before using calibration. -/
theorem highCalibrated_tilt_readback {ρ : Law} {Γ : ChannelLaw} (h : Calibrated ρ Γ)
    (hM : 0<highWMoment Γ 0) {g : UnitInterval→ℝ} (hg : Measurable g) :
    highWMoment Γ 0*(∫ x,g x ∂(highTiltScalar Γ hM).toMeasure)=
      ∫ x:UnitInterval,x.val*g x ∂ρ.toMeasure := by
  rw [highTilt_test Γ hM hg,highCalibrated_weighted_projection h hg]
  field_simp [hM.ne']

/-- Original marks in the repository's two-arm update, identified by
induction before applying arbitrary tests to their full weighted arm. -/
theorem highWeighted_actual_arm (d : ℝ) (Γ : ChannelLaw) :
    highWeightedPoisson d (pushPair avoid_cont Γ Γ)=armPair d Γ := by
  have h (n : ℕ) : highWeightedBranch (pushPair avoid_cont Γ Γ) n=branch Γ n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [highWeightedBranch,branch,ih]
  unfold highWeightedPoisson armPair
  congr 1
  exact funext h

end Response.SATSign
