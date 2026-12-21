module

public import Response.SAT.Tilted
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT
open ER (Law UnitInterval)
variable {ρ : Law} {μ : ChannelLaw} {d : ℝ}

theorem push_pos {f : UnitInterval → UnitInterval → UnitInterval}
    (hf : Continuous (Function.uncurry f)) {P Q : Law}
    (h : ∀ᵐ x ∂independent P Q, 0 < (f x.1 x.2).val) :
    ∀ᵐ x ∂(pushScalar hf P Q).toMeasure, 0 < x.val := by
  change ∀ᵐ x ∂(independent P Q).map (Function.uncurry f), 0 < x.val
  exact (ae_map_iff hf.measurable.aemeasurable
    (measurableSet_lt measurable_const measurable_subtypeVal)).mpr h

theorem branch_pos (hr : Regular ρ) (j : ℕ) :
    ∀ᵐ x ∂(priorBranch ρ j).toMeasure, 0 < x.val := by
  induction j with
  | zero =>
    rw [show (priorBranch ρ 0).toMeasure = Measure.dirac fullValue from rfl]
    simp [fullValue]
  | succ j ih =>
    have hp : ∀ᵐ x ∂(pushScalar avoid_cont ρ ρ).toMeasure, 0 < x.val := by
      apply push_pos
      have hh : ∀ᵐ x ∂independent ρ ρ, x.1.val < 1 :=
        Measure.quasiMeasurePreserving_fst.ae hr.1
      filter_upwards [hh] with p h
      exact sub_pos.mpr ((mul_le_of_le_one_right p.1.property.1 p.2.property.2).trans_lt h)
    rw [priorBranch]
    apply push_pos
    exact ((Measure.quasiMeasurePreserving_fst.ae ih).and
      (Measure.quasiMeasurePreserving_snd.ae hp)).mono (fun _ h => mul_pos h.1 h.2)

theorem Regular.positive (hr : Regular ρ) (d : ℝ) : positiveStar d ρ := by
  have hp : ∀ᵐ x ∂(armPrior d ρ).toMeasure, 0 < x.val := by
    have he : (armPrior d ρ).toMeasure = Measure.sum (fun j =>
        ENNReal.ofReal (ER.poissonMass (max d 0) j) • (priorBranch ρ j).toMeasure) := rfl
    rw [he]
    exact Measure.ae_sum_iff.mpr fun j => Measure.ae_smul_measure (branch_pos hr j) _
  have hh : ∀ᵐ x ∂independent (armPrior d ρ) (armPrior d ρ), 0 < x.1.val :=
    Measure.quasiMeasurePreserving_fst.ae hp
  exact hh.mono fun p hx => W_pos hx p.2.property.1 p.2.property.2

theorem admissible (hr : Regular ρ) (hs : scalar d ρ = ρ) (h : Calibrated ρ μ) :
    Calibrated ρ (transform d μ) := by
  have hh := output_calibrated h (hr.positive d)
  rwa [hs] at hh
end Response.SAT
#print axioms Response.SAT.admissible
