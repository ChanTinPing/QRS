module

public import BookPrivateCavitySameMStaticPathOverlap
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM

variable {V : Type*} [DecidableEq V]

/-- If two paths have common endpoints but a step of the first path is missing from the
second, the common-step graph has at least two components, including isolated tips. -/
theorem common_step_bound_of_missing {k l : ℕ} (P : NumberedTipPath V k)
    (Q : NumberedTipPath V l) (j : Fin k)
    (hz : (0 : Fin (k+1))∈commonTipSlots P Q)
    (he : Fin.last k∈commonTipSlots P Q) (hj : j∉commonStepSlots P Q) :
    (numberedSteps P∩numberedSteps Q).card≤(numberedTipSet P∩numberedTipSet Q).card-2 := by
  let S := (commonTipSlots P Q).filter (fun x=>j.castSucc<x)
  have hS : S.Nonempty := by
    refine ⟨Fin.last k,Finset.mem_filter.mpr ⟨he,?_⟩⟩
    exact j.isLt
  let b := S.min' hS
  have hb : b ∈ S := Finset.min'_mem S hS
  obtain ⟨hbS,hjb⟩ := Finset.mem_filter.mp hb
  apply commonStep_two_gap_bound P Q 0 b hz hbS
  · intro hh
    rw [←hh] at hjb
    exact (Nat.not_lt_zero _ hjb)
  · intro i _ hi
    have h := congrArg Fin.val hi
    simp at h
  · intro i hi hiB
    have hiS := (commonStep_in_commonTip P Q i hi).1
    have h1 : j.val < b.val := hjb
    have h2 : i.val+1=b.val := congrArg Fin.val hiB
    by_cases hEq : i=j
    · exact hj (hEq ▸ hi)
    · have hlt : j.castSucc < i.castSucc := by
        have hne : i.val≠j.val := fun h=>hEq (Fin.ext h)
        change j.val < i.val
        omega
      have hlow : b ≤ i.castSucc := Finset.min'_le S _ (Finset.mem_filter.mpr ⟨hiS,hlt⟩)
      change b.val ≤ i.val at hlow
      omega

end JSP960.BookPrivateCavity.SameM
