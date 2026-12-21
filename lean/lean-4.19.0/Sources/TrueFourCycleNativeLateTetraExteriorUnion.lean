module

public import TrueFourCycleNativeLateTypedSuffixEnvelope
@[expose] public section

/-! Finite redistribution of the two length indices and flag
over the unchanged accepted prefix. The full marked event may
be nonmeasurable; countable subadditivity is enough. -/
namespace JSP960.TrueFourCycle
open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section

theorem accepted_prefix_marked_mass_le_finite_deck_sum
    {H J : Type*} [Fintype J] {I X : H→Type*}
    [∀ h,Fintype (I h)] [∀ h,MeasurableSpace (X h)]
    (Q : CodegreeMomentAssembly.OutcomeLaw H)
    (μ : (h : H)→Measure (X h)) (hμ : ∀ h,IsFiniteMeasure (μ h))
    (event : (h : H)→I h→Set (X h))
    (slice : J→(h : H)→I h→Set (X h))
    (hCover : ∀ h∈Q.outcomes,∀ u,event h u⊆⋃ j,slice j h u) :
    (∑ h∈Q.outcomes,Q.weight h*(∑ u : I h,(μ h (event h u)).toReal)) ≤
      ∑ j : J,∑ h∈Q.outcomes,Q.weight h*(∑ u : I h,(μ h (slice j h u)).toReal) := by
  classical
  have hS (h : H) (hh : h∈Q.outcomes) (u : I h) :
      (μ h (event h u)).toReal≤∑ j : J,(μ h (slice j h u)).toReal := by
    letI : IsFiniteMeasure (μ h) := hμ h
    have hTiny : ∑ j : J,μ h (slice j h u) ≠⊤ :=
      ENNReal.sum_ne_top.mpr (fun j _=>measure_ne_top (μ h) (slice j h u))
    have h₀ : μ h (event h u) ≤ μ h (⋃ j : J,slice j h u) := measure_mono (hCover h hh u)
    have h₁ : μ h (⋃ j : J,slice j h u)≤∑ j : J,μ h (slice j h u) :=
      measure_iUnion_fintype_le (μ h) (fun j=>slice j h u)
    have hf := h₀.trans h₁
    rw [←ENNReal.toReal_sum (fun j _=>measure_ne_top (μ h) (slice j h u))]
    exact ENNReal.toReal_mono hTiny hf
  calc
    _ ≤ ∑ h∈Q.outcomes,Q.weight h*(∑ u : I h,∑ j : J,(μ h (slice j h u)).toReal) :=
      Finset.sum_le_sum (fun h hh=>mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun u _=>hS h hh u)) (Q.weight_nonneg h hh))
    _ = ∑ h∈Q.outcomes,∑ j : J,∑ u : I h,Q.weight h*(μ h (slice j h u)).toReal := by
      apply Finset.sum_congr rfl
      intro h _
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]

end
end JSP960.TrueFourCycle
