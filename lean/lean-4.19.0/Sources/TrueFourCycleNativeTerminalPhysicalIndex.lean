module

public import TrueFourCycleNativeTerminalRate
@[expose] public section

/-! The annealed union bound is over fixed physical labels, not
host-dependent root ordinals, so each prefix support probability is
paid in the right order. -/
namespace JSP960.TrueFourCycle
open JSP960.CodegreeMomentAssembly
open JSP960.BookJointSurvival MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem mixed_clock_physical_index_sum
    {H I : Type*} [Fintype I]
    {J X : H→Type*} [∀ h,Fintype (J h)] [∀ h,MeasurableSpace (X h)]
    (Q : OutcomeLaw H) (clock : ∀ h,Measure (X h))
    (hFin : ∀ h,IsFiniteMeasure (clock h))
    (index : ∀ h,J h↪I)
    (A : ∀ h,J h→Set (X h)) (C : I→∀ h,Set (X h))
    (hCover : ∀ h∈Q.outcomes,∀ j,A h j⊆C (index h j) h) :
    (∑ h∈Q.outcomes,Q.weight h*(∑ j,(clock h (A h j)).toReal)) ≤
       ∑ i,mixedClockMass Q clock (C i) := by
  classical
  unfold mixedClockMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro h hh
  rw [←Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Q.weight_nonneg h hh)
  letI : IsFiniteMeasure (clock h) := hFin h
  calc
    _ ≤ ∑ j,(clock h (C (index h j) h)).toReal :=
      Finset.sum_le_sum (fun j _ =>
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (hCover h hh j)))
    _ = ∑ i∈Finset.univ.map (index h),(clock h (C i h)).toReal :=
      by rw [Finset.sum_map]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => ENNReal.toReal_nonneg)

theorem finite_weighted_const_bound
    {H : Type*} (Q : OutcomeLaw H) (f : H→ℝ) {u : ℝ}
    (h : ∀ t∈Q.outcomes,f t≤u) :
    (∑ t∈Q.outcomes,Q.weight t*f t)≤u := by
  calc
    _ ≤ ∑ t∈Q.outcomes,Q.weight t*u :=
      Finset.sum_le_sum (fun t ht => mul_le_mul_of_nonneg_left (h t ht) (Q.weight_nonneg t ht))
    _ = u := by rw [←Finset.sum_mul,Q.total,one_mul]

end
end JSP960.TrueFourCycle

