module

public import TrueFourCycleNativeGeometryStopFibers
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
@[expose] public section

/-! Pinning measured priorities does not create a tie obstruction.
For every distinct vector of pinned values the remaining iid
physical clocks still give distinct values almost surely. Bad
pinned vectors are null in the final old marginal, not a
restriction on the actual deletion history. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival JSP960.BookJointSurvival JSP960.BookJointSurvival.FirstRead
open MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {K J : Type*} [Fintype K] [Fintype J]

theorem physical_pins_ae_injective_completion
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (key : J↪K) (u : J→ℝ) (hu : Function.Injective u) :
    ∀ᵐ z ∂(PriorityClockLaw.clockMeasure μ),Function.Injective (overwritePinned key u z) := by
  classical
  have hA : ∀ᵐ z : freeIndices key→ℝ ∂(PriorityClockLaw.clockMeasure μ),
      ∀ i j,z i≠u j := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    rw [ae_iff]
    have hEq : {a : freeIndices key→ℝ | ¬a i ≠ u j}=
        (fun z : freeIndices key→ℝ=>z i)⁻¹'({u j}:Set ℝ) := by
      ext a
      simp
    rw [hEq]
    unfold PriorityClockLaw.clockMeasure
    exact Measure.pi_eval_preimage_null (μ:=fun _ : freeIndices key=>μ) (i:=i)
      (s:=({u j}:Set ℝ)) (measure_singleton (u j))
  filter_upwards [hA,PriorityClockLaw.ae_injective (I:=freeIndices key) μ] with z hNe hz
  intro a b h
  by_cases ha : a∈range key
  · obtain ⟨i,rfl⟩ := ha
    by_cases hb : b∈range key
    · obtain ⟨j,rfl⟩ := hb
      rw [overwritePinned_at_pinned_coordinate,overwritePinned_at_pinned_coordinate] at h
      exact congrArg key (hu h)
    · rw [overwritePinned_at_pinned_coordinate] at h
      have hh : overwritePinned key u z b=z ⟨b,hb⟩ := by simp [overwritePinned,hb]
      rw [hh] at h
      exact (hNe ⟨b,hb⟩ i h.symm).elim
  · have ha' : overwritePinned key u z a=z ⟨a,ha⟩ := by simp [overwritePinned,ha]
    rw [ha'] at h
    by_cases hb : b∈range key
    · obtain ⟨j,rfl⟩ := hb
      rw [overwritePinned_at_pinned_coordinate] at h
      exact (hNe ⟨a,ha⟩ j h).elim
    · have hh : overwritePinned key u z b=z ⟨b,hb⟩ := by simp [overwritePinned,hb]
      rw [hh] at h
      exact congrArg Subtype.val (hz h)

theorem withDensity_overwrites_bad_pin_ties_irrelevant
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] (w : (J→ℝ)→ℝ≥0∞) :
    let v := fun u=>if Function.Injective u then w u else ⊤
    (PriorityClockLaw.clockMeasure μ).withDensity v=(PriorityClockLaw.clockMeasure μ).withDensity w := by
  classical
  intro v
  apply withDensity_congr_ae
  exact (PriorityClockLaw.ae_injective (I:=J) μ).mono (fun u hu=>ite_eq_left hu)

end
end JSP960.TrueFourCycle

