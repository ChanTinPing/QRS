module

public import TrueFourCycleOffFixedPaidMass
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory
open scoped Classical
open JSP960.BookJointSurvival JSP960.BookPrivateCavity
noncomputable section

/-- Restrict the ambient physical tape to any eligible roster containing
the designated pivot, keeping all real replica coordinates. -/
def restrictOffEmbedding {J I : Type*} (e : J↪I) (off : J) :
    ClockWithout off ↪ ClockWithout (e off) :=
  ⟨fun j=>⟨e j.val,fun h=>j.property (e.injective h)⟩,
    fun _ _ h=>Subtype.ext (e.injective (congrArg Subtype.val h))⟩

theorem restrict_off_clock_preserving {J I : Type*} [Fintype J] [Fintype I]
    (e : J↪I) (off : J) :
    MeasurePreserving (fun x : ClockWithout (e off)→ℝ=>x ∘ restrictOffEmbedding e off)
      (PriorityClockLaw.clockMeasure clockMeasure)
      (PriorityClockLaw.clockMeasure clockMeasure) := by
  classical
  exact FirstRead.clock_marginal_embedding clockMeasure (restrictOffEmbedding e off)

theorem fill_off_clock_commutes_with_physical_restriction
    {J I : Type*} (e : J↪I) (off : J) (v : ℝ) (x : ClockWithout (e off)→ℝ) :
    (fillOffClock (e off) v x) ∘ e =
      fillOffClock off v (x ∘ restrictOffEmbedding e off) := by
  classical
  funext j
  by_cases h : j=off
  · subst j
    simp [fillOffClock]
  · have he : e j≠e off := fun hh=>h (e.injective hh)
    simp [fillOffClock,h,he,restrictOffEmbedding]
    rfl

/-- Only the ≤ direction is needed for annealed witness covers.
A measurable hull gives it for ANY canonical certificate fiber; thus
transporting a paid upper bound does not require proving the raw
certificate set measurable first. -/
theorem restrict_off_clock_outer_mass_le
    {J I : Type*} [Fintype J] [Fintype I] (e : J↪I) (off : J)
    (F : Set (ClockWithout off→ℝ)) :
    PriorityClockLaw.clockMeasure clockMeasure
      ((fun x : ClockWithout (e off)→ℝ=>x ∘ restrictOffEmbedding e off) ⁻¹' F) ≤
      PriorityClockLaw.clockMeasure clockMeasure F := by
  let ν : Measure (ClockWithout off→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
  let R := fun x : ClockWithout (e off)→ℝ=>x ∘ restrictOffEmbedding e off
  have hR := restrict_off_clock_preserving e off
  calc
    _ ≤ PriorityClockLaw.clockMeasure clockMeasure (R ⁻¹' toMeasurable ν F) :=
      measure_mono (Set.preimage_mono (subset_toMeasurable ν F))
    _ = ν (toMeasurable ν F) := hR.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet
    _ = _ := measure_toMeasurable F

#print axioms restrict_off_clock_preserving
#print axioms fill_off_clock_commutes_with_physical_restriction
#print axioms restrict_off_clock_outer_mass_le
end
end JSP960.TrueFourCycle
