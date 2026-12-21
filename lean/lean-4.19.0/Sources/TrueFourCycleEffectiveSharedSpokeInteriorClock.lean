module

public import TrueFourCycleEffectiveSharedSpokeLastClock
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory
noncomputable section

abbrev EffectiveInteriorSpokeClockData (p q : ℕ) :=
  (Fin p→ℝ)×(ℝ×(ℝ×(Fin q→ℝ)))

def effectiveInteriorSpokeClockData {L p q : ℕ} (h : p+1+(q+1)=L) :
    (Fin L→ℝ) ≃ᵐ EffectiveInteriorSpokeClockData p q :=
  (effectiveSpokeClockData h).trans
    (((effectiveLastClockData p).prodCongr
      ((effectiveLastClockData q).trans (MeasurableEquiv.prodComm))).trans
      (MeasurableEquiv.prodAssoc))

theorem effective_interior_spoke_clock_data_preserves {L p q : ℕ} (h : p+1+(q+1)=L)
    (μ : Fin L→Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    let μL : Fin (p+1)→Measure ℝ := fun i=>μ (effectiveSpokeClockEquiv h (.inl i))
    let μR : Fin (q+1)→Measure ℝ := fun i=>μ (effectiveSpokeClockEquiv h (.inr i))
    MeasurePreserving (effectiveInteriorSpokeClockData h) (Measure.pi μ)
      ((Measure.pi fun i : Fin p=>μL (effectiveLastClockIndex p (.inl i))).prod
        ((μL (Fin.last p)).prod
          ((μR (Fin.last q)).prod (Measure.pi fun i : Fin q=>μR (effectiveLastClockIndex q (.inl i)))))) := by
  dsimp only
  let μL : Fin (p+1)→Measure ℝ := fun i=>μ (effectiveSpokeClockEquiv h (.inl i))
  let μR : Fin (q+1)→Measure ℝ := fun i=>μ (effectiveSpokeClockEquiv h (.inr i))
  have hL := effective_last_clock_data_preserves p μL
  have hR := effective_last_clock_data_preserves q μR
  have hCore := hL.prod ((Measure.measurePreserving_swap (μ:=Measure.pi fun i : Fin q=>μR
    (effectiveLastClockIndex q (.inl i))) (ν:=μR (Fin.last q))).comp hR)
  have hA := measurePreserving_prodAssoc
    (Measure.pi fun i : Fin p=>μL (effectiveLastClockIndex p (.inl i)))
    (μL (Fin.last p))
    ((μR (Fin.last q)).prod (Measure.pi fun i : Fin q=>μR (effectiveLastClockIndex q (.inl i))))
  exact (hA.comp hCore).comp (effective_spoke_clock_data_preserves h μ)

theorem effective_interior_spoke_clock_send_values {L p q : ℕ} (h : p+1+(q+1)=L)
    (marks : Fin L→ℝ) :
    let w := effectiveInteriorSpokeClockData h marks
    (∀ i : Fin p,w.1 i=marks ⟨i.val,by omega⟩) ∧
      w.2.1=marks ⟨p,by omega⟩ ∧
      w.2.2.1=marks ⟨p+1,by omega⟩ ∧
      ∀ i : Fin q,w.2.2.2 i=marks ((⟨i.val,by omega⟩ : Fin L).rev) := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    change (effectiveLastClockData p (effectiveSpokeClockData h marks).1).1 i=_
    rw [effective_last_clock_data_left,effective_spoke_clock_data_left]
    rfl
  · change (effectiveLastClockData p (effectiveSpokeClockData h marks).1).2=_
    rw [effective_last_clock_data_value,effective_spoke_clock_data_left]
    rfl
  · change (effectiveLastClockData q (effectiveSpokeClockData h marks).2).2=_
    rw [effective_last_clock_data_value,effective_spoke_clock_data_right]
    congr 1
    apply Fin.ext
    rw [Fin.val_rev]
    simp only [Fin.val_last]
    omega
  · intro i
    change (effectiveLastClockData q (effectiveSpokeClockData h marks).2).1 i=_
    rw [effective_last_clock_data_left,effective_spoke_clock_data_right]
    rfl

#print axioms effective_interior_spoke_clock_data_preserves
#print axioms effective_interior_spoke_clock_send_values
end
end JSP960.TrueFourCycle
