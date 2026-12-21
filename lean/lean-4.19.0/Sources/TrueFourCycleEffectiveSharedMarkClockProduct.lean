module

public import TrueFourCycleEffectiveSharedMarkClockIndex
public import TrueFourCycleEffectiveTapeFactorization
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory
noncomputable section

abbrev EffectiveMeetingMarkData {L : ℕ} (j : Fin L) :=
  (Fin j.val→ℝ) × (ℝ × (Fin j.rev.val→ℝ))

def effectiveSharedMarkData {L : ℕ} (j : Fin L) :
    (Fin L→ℝ) ≃ᵐ EffectiveMeetingMarkData j :=
  (effectiveTapeCoordinateSplit (effectiveMeetingClockEquiv j)).trans
    ((MeasurableEquiv.refl _).prodCongr
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ Fin j.rev.val => ℝ)).trans
        ((MeasurableEquiv.piUnique (fun _ : Unit => ℝ)).prodCongr (MeasurableEquiv.refl _))))

theorem effective_shared_mark_data_preserves {L : ℕ} (j : Fin L)
    (μ : Fin L→Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    MeasurePreserving (effectiveSharedMarkData j) (Measure.pi μ)
      ((Measure.pi fun i : Fin j.val=>μ (effectiveMeetingClockEquiv j (.inl i))).prod
        ((μ j).prod (Measure.pi fun i : Fin j.rev.val=>μ (effectiveMeetingClockEquiv j (.inr (.inr i)))))) := by
  let e := effectiveMeetingClockEquiv j
  have h1 := effectiveTapeCoordinateSplit_preserves e μ
  let mL := Measure.pi (fun i : Fin j.val => μ (e (.inl i)))
  let mX := fun i : Unit ⊕ Fin j.rev.val=>μ (e (.inr i))
  have h2 := (MeasurePreserving.id mL).prod (measurePreserving_sumPiEquivProdPi mX)
  have h3 := (MeasurePreserving.id mL).prod
    ((measurePreserving_piUnique (fun i : Unit=>mX (.inl i))).prod
      (MeasurePreserving.id (Measure.pi fun i : Fin j.rev.val=>mX (.inr i))))
  exact ((h3.comp h2).comp h1)

theorem effective_shared_mark_data_left {L : ℕ} (j : Fin L) (x : Fin L→ℝ) (i : Fin j.val) :
    (effectiveSharedMarkData j x).1 i = x (effectiveMeetingClockEquiv j (.inl i)) :=
  effectiveTapeCoordinateSplit_left (effectiveMeetingClockEquiv j) x i

theorem effective_shared_mark_data_center {L : ℕ} (j : Fin L) (x : Fin L→ℝ) :
    (effectiveSharedMarkData j x).2.1 = x j :=
  effectiveTapeCoordinateSplit_right (effectiveMeetingClockEquiv j) x (.inl ())

theorem effective_shared_mark_data_right {L : ℕ} (j : Fin L) (x : Fin L→ℝ)
    (i : Fin j.rev.val) :
    (effectiveSharedMarkData j x).2.2 i = x (effectiveMeetingClockEquiv j (.inr (.inr i))) :=
  effectiveTapeCoordinateSplit_right (effectiveMeetingClockEquiv j) x (.inr i)

#print axioms effective_shared_mark_data_preserves
end
end JSP960.TrueFourCycle
