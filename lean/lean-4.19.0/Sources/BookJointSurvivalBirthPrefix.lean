module

public import BookJointSurvivalPhysicalCutoff
@[expose] public section

/-! A label already known in a genuine chronological prefix has its
unique global birth record *in that prefix*. In particular a reverse
traversal of a known birth face cannot reference a future recorded
birth. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual PhysicalInvocation

variable {O C : Type*} {g : Graph} {os : List Offer}
variable (P : Presentation O C g os)

theorem firstIntroductions_no_initial (seen : Finset ℕ) (xs : List PivotVisit)
    {v : PivotVisit} (h : v ∈ firstIntroductions seen xs) : v.third ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [firstIntroductions] at h
  | cons a xs ih =>
    intro hold
    have hp : v.third ∈ insert a.third seen := Finset.mem_insert.mpr (Or.inr hold)
    rw [firstIntroductions] at h
    split at h
    · exact (ih _ h) hp
    · rename_i hnew
      rcases List.mem_cons.mp h with rfl | hh
      · exact hnew hold
      · exact (ih _ hh) hp

/-- A fixed full birth label already present at the earlier time belongs
to the earlier first-introduction list with the same pivot record. -/
theorem full_birth_from_earlier_prefix
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {xs ys : List (Action C O)}
    (h : Chronology P seen (xs++ys)) (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2)
    (hSeed : seed ⊆ within seen g.toFinset)
    (i : Fin (firstIntroductions seen (timelineVisits P (xs++ys))).length) :
    let L := h.birthLog P hHost hCanon hSeed
    L.label i ∈ advance P seen xs →
    ∃ early late a b, xs = early++Action.invoke a b::late ∧
      (visit P a b).third = L.label i ∧ (visit P a b).pivot = L.parent i ∧
      (visit P a b).third ∉ advance P seen early := by
  intro L hOld
  let v := (firstIntroductions seen (timelineVisits P (xs++ys))).get i
  have hv : v ∈ firstIntroductions seen (timelineVisits P (xs++ys)) := List.get_mem _ _
  have hz : v.third = L.label i := rfl
  have hP : v.pivot = L.parent i := rfl
  rw [timelineVisits_append,firstIntroductions_append] at hv
  rcases List.mem_append.mp hv with hh | hh
  · obtain ⟨early,late,a,b,hx,hV,hN⟩ := firstIntro_actual_birth P hh
    exact ⟨early,late,a,b,hx,(congrArg PivotVisit.third hV.symm).trans hz,congrArg PivotVisit.pivot hV.symm |>.trans hP,
      hV ▸ hN⟩
  · exfalso
    apply firstIntroductions_no_initial _ _ hh
    rw [hz]
    rw [advance_eq_seenAfter] at hOld
    exact hOld

end JSP960.BookJointSurvival.Timeline
