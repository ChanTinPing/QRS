module

public import TrueFourCycleEffectiveSharedSpokeFubini
public import Mathlib.Logic.Equiv.Fin.Basic
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory
noncomputable section

def effectiveLastClockIndex (p : ℕ) : Fin p⊕Unit ≃ Fin (p+1) :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv

theorem effective_last_clock_index_last (p : ℕ) :
    effectiveLastClockIndex p (.inr ())=Fin.last p := by
  apply Fin.ext
  change p+((Equiv.ofUnique Unit (Fin 1)) ()).val=p
  have hi := ((Equiv.ofUnique Unit (Fin 1)) ()).isLt
  omega

def effectiveLastClockData (p : ℕ) : (Fin (p+1)→ℝ) ≃ᵐ ((Fin p→ℝ)×ℝ) :=
  (effectiveTapeCoordinateSplit (effectiveLastClockIndex p)).trans
    ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.piUnique (fun _ : Unit=>ℝ)))

theorem effective_last_clock_data_preserves (p : ℕ)
    (μ : Fin (p+1)→Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    MeasurePreserving (effectiveLastClockData p) (Measure.pi μ)
      ((Measure.pi fun i : Fin p=>μ (effectiveLastClockIndex p (.inl i))).prod (μ (Fin.last p))) := by
  have h := effectiveTapeCoordinateSplit_preserves (effectiveLastClockIndex p) μ
  have h₂ := ((MeasurePreserving.id _).prod
    (measurePreserving_piUnique (fun i : Unit=>μ (effectiveLastClockIndex p (.inr i))))).comp h
  have hUnit : (default : Unit)=() := rfl
  rw [hUnit,effective_last_clock_index_last] at h₂
  exact h₂

theorem effective_last_clock_data_value (p : ℕ) (x : Fin (p+1)→ℝ) :
    (effectiveLastClockData p x).2=x (Fin.last p) := by
  rw [←effective_last_clock_index_last]
  exact effectiveTapeCoordinateSplit_right (effectiveLastClockIndex p) x ()

theorem effective_last_clock_data_left (p : ℕ) (x : Fin (p+1)→ℝ) (i : Fin p) :
    (effectiveLastClockData p x).1 i=x i.castSucc :=
  effectiveTapeCoordinateSplit_left (effectiveLastClockIndex p) x i

#print axioms effective_last_clock_data_preserves
end
end JSP960.TrueFourCycle
