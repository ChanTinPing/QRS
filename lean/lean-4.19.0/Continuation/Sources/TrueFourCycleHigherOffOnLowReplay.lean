module

public import TrueFourCycleHigherOffGuardedSwapDebt
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset
open JSP960.BookJointSurvival.FirstRead JSP960.BookSingleSurvival.Continuous JSP960.CodegreeMomentAssembly
open scoped Classical ENNReal
noncomputable section

/-- Extend the selector by identity off the actual low-excess set. Thus
the native trace replay need only give stability and closure on that set. -/
theorem higher_off_rank_cell_of_on_low_replay
    {I R : Type*} [Fintype I] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (D : OutcomeLaw R) (x : R→Fin 4→ℝ) (S : Finset (Fin 4)) (f : (I→ℝ)→ℝ)
    (hRank : suffixCenteredMoment D x S = ∫ y,f y ∂(Measure.pi (fun _ : I=>ν)))
    (hIntegrable : Integrable f (Measure.pi (fun _ : I=>ν)))
    (hAbs : ∀ y,|f y|≤1)
    (low rawBad excessTwo : Set (I→ℝ)) (hLow : MeasurableSet low)
    (hCover : lowᶜ⊆rawBad ∪ excessTwo)
    (p : (I→ℝ)→Equiv.Perm I)
    (hMeas : ∀ e,MeasurableSet {y | p y=e})
    (hInv : ∀ y∈low,Function.Involutive (p y))
    (hKeep : ∀ y∈low,readPerm (p y) y ∈ low)
    (hReplay : ∀ y∈low,p (readPerm (p y) y)=p y)
    (hSign : ∀ y∈low,f (readPerm (p y) y)=-f y) :
    |suffixCenteredMoment D x S| ≤
      (Measure.pi (fun _ : I=>ν) rawBad).toReal+
      (Measure.pi (fun _ : I=>ν) excessTwo).toReal := by
  classical
  let P (y : I→ℝ) := if y∈low then p y else Equiv.refl I
  have hPHi (y) (hy : y∈low) : P y=p y := ite_eq_left hy
  have hPLo (y) (hy : y∉low) : P y=Equiv.refl I := ite_eq_right hy
  have hId (y : I→ℝ) : readPerm (Equiv.refl I) y=y := by
    funext i
    rfl
  apply higher_off_rank_cell_abs_le_bad_clock_mass ν D x S f hRank hIntegrable hAbs
    low rawBad excessTwo hLow hCover P
  · intro e
    have he : {y | P y=e} =
        (low ∩ {y | p y=e}) ∪ (lowᶜ ∩ {y | Equiv.refl I=e}) := by
      ext y
      by_cases hy : y∈low <;> simp [P,hy]
    rw [he]
    exact (hLow.inter (hMeas e)).union (hLow.compl.inter (MeasurableSet.const _))
  · intro y
    by_cases hy : y∈low
    · rw [hPHi y hy]
      exact hInv y hy
    · rw [hPLo y hy]
      intro i
      rfl
  · intro y
    by_cases hy : y∈low
    · rw [hPHi y hy,hPHi _ (hKeep y hy),hReplay y hy]
    · rw [hPLo y hy,hId,hPLo y hy]
  · intro y
    by_cases hy : y∈low
    · rw [hPHi y hy]
      exact iff_of_true (hKeep y hy) hy
    · rw [hPLo y hy,hId]
  · intro y hy
    rw [hPHi y hy]
    exact hSign y hy

#print axioms higher_off_rank_cell_of_on_low_replay
end
end JSP960.TrueFourCycle
