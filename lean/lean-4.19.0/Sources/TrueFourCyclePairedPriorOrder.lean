module

public import TrueFourCyclePairedPriorCuts
@[expose] public section

/-! The ordinary part of a genuinely entered signed path uses distinct
physical priorities, strictly decreasing across the alternating tapes.
The terminal pivot is separate and need not agree across tapes. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival.Visits
noncomputable section

variable {O V T : Type*} [LinearOrder V]

theorem pairedPivotPath_paid_marks_ordered
    (children : O → List O) (kind : O → T) (target : T)
    (k : ℕ) {left right : O → V} {t : V} {rs path : List O}
    (h : PairedPivotPath children kind target k left right t rs path) :
    (∀ o ∈ path.dropLast, kind o ≠ target ∧ left o = right o ∧ left o < t) ∧
      path.dropLast.Pairwise (fun a b => left b < left a) := by
  induction k generalizing left right t rs path with
  | zero => cases h
  | succ k ih =>
    cases path with
    | nil => cases h
    | cons o ps =>
      rcases h with ⟨_,hTime,_,_,_,_,hEnd⟩
      rcases hEnd with ⟨_,rfl⟩ | ⟨hNe,hAgree,_,hTail⟩
      · simp
      · have hNone : ps ≠ [] := by
          intro hP
          subst ps
          cases k <;> cases hTail
        rw [List.dropLast_cons_of_ne_nil hNone]
        obtain ⟨hT,hOrd⟩ := ih hTail
        constructor
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨hNe,hAgree,hAgree.symm ▸ hTime⟩
          · obtain ⟨hpN,hEq,hLt⟩ := hT _ hp
            exact ⟨hpN,hEq.symm,hEq ▸ (hLt.trans hTime)⟩
        · apply List.pairwise_cons.mpr
          constructor
          · intro p hp
            obtain ⟨_,hEq,hLt⟩ := hT _ hp
            exact hAgree.symm ▸ (hEq ▸ hLt)
          · refine hOrd.imp_of_mem ?_
            intro a b ha hb h
            rw [← (hT a ha).2.1,← (hT b hb).2.1]
            exact h

theorem pairedPivotPath_paid_physical_types_nodup
    (children : O → List O) (kind : O → T) (target : T)
    (k : ℕ) {left right : O → V} {t : V} {rs path : List O}
    (h : PairedPivotPath children kind target k left right t rs path)
    (hType : ∀ o p, kind o = kind p → left o = left p) :
    (path.dropLast.map kind).Nodup := by
  have hO := (pairedPivotPath_paid_marks_ordered children kind target k h).2
  change (path.dropLast.map kind).Pairwise (· ≠ ·)
  rw [List.pairwise_map]
  apply hO.imp
  intro a b hab heq
  exact (ne_of_gt hab) (hType a b heq)

end
end JSP960.TrueFourCycle

