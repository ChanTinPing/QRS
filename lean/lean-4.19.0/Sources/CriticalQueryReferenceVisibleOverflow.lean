module

public import CriticalQueryReferenceVisibleCount
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset Predictable Poissonization
noncomputable section
variable {A J : Type*} [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J]

theorem reference_sum_min_floor {I : Type*} [Fintype I] (f : I→ℕ) (C : ℕ) :
    min C (∑ i,f i)≤∑ i,min C (f i) := by
  classical
  by_cases h : ∃ i,C≤f i
  · obtain ⟨i,hi⟩ := h
    have hs : min C (f i)≤∑ j,min C (f j) :=
      single_le_sum (fun j _ => Nat.zero_le (min C (f j))) (mem_univ i)
    rw [Nat.min_eq_left hi] at hs
    exact (Nat.min_le_left ..).trans hs
  · have hh (i : I) : min C (f i)=f i := Nat.min_eq_right (le_of_not_ge (fun hi => h ⟨i,hi⟩))
    simp_rw [hh]
    exact Nat.min_le_right ..

theorem referenceVisibleReport_birth_count_clipped_floor
    (bin : A→J) (W m : ℕ) (w : Fin m→Option A→Bool) :
    min (W+2) (∑ i,if w i none then (1:ℕ) else 0)≤
      visibleBirthCount (referenceVisibleReport bin W m w) := by
  classical
  let f (i : Fin m) (j : Option J) := if referenceMarkOutcome bin (w i)=some j then (1:ℕ) else 0
  have hSum (i : Fin m) : (∑ j,f i j)=(if w i none then (1:ℕ) else 0) := by
    cases hZ : referenceMarkOutcome bin (w i) with
    | none =>
      have hN := (referenceMarkOutcome_none bin (w i)).mp hZ
      simp [f,hN,hZ]
    | some j =>
      have hN : w i none=true := by
        by_contra hn
        exact Option.some_ne_none _ (hZ.symm.trans ((referenceMarkOutcome_none bin (w i)).mpr hn))
      simp [f,hZ,hN,eq_comm]
  have hM : (∑ j,∑ i,f i j)=∑ i,if w i none then (1:ℕ) else 0 := by
    rw [sum_comm]
    exact sum_congr rfl (fun i _=>hSum i)
  unfold visibleBirthCount
  simp_rw [referenceVisibleReport_bucket_exact]
  change _≤∑ j,min (W+2) (∑ i,f i j)
  rw [←hM]
  exact reference_sum_min_floor _ _

/-- If the width guard is exceeded after a real pop, the clipped report
still detects it. Consequently physical guarding can be latched by a
visible prefix, even if the first violating batch itself is clipped. -/
theorem referenceVisibleReport_detects_width_exit
    (bin : A→J) (W m width : ℕ) (w : Fin m→Option A→Bool)
    (hExit : W<width-1+(∑ i,if w i none then (1:ℕ) else 0)) :
    W<width-1+visibleBirthCount (referenceVisibleReport bin W m w) := by
  by_cases h : (∑ i,if w i none then (1:ℕ) else 0)≤W+2
  · rwa [referenceVisibleReport_birth_count bin W m w h]
  · have hh := referenceVisibleReport_birth_count_clipped_floor bin W m w
    rw [Nat.min_eq_left (le_of_not_ge h)] at hh
    omega

end
end JSP960.CriticalQuery.Reference
