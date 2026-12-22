module

public import TrueFourCycleEffectiveSharedMarkClockProduct
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset Set
open scoped BigOperators
noncomputable section

theorem effective_left_deadline_prefix_congr {L k : ℕ}
    (x y : Fin L→ℝ) (h : ∀ i : Fin L,i.val<k→x i=y i)
    (t : ℝ) (i : EffectivePathLifeKey L) :
    effectiveLeftDeadline x k t i = effectiveLeftDeadline y k t i := by
  cases i with
  | inl i =>
    simp only [effectiveLeftDeadline]
    split
    · rfl
    · split
      · congr 1
        exact h _ (by dsimp; omega)
      · rfl
  | inr i =>
    simp only [effectiveLeftDeadline]
    split
    · congr 1
      exact h i (by assumption)
    · rfl

theorem effective_window_prefix_congr {L k : ℕ}
    (x y : Fin L→ℝ) (h : ∀ i : Fin L,i.val<k→x i=y i) (a b : ℝ) :
    EffectiveOrderedMarkWindow x k a b ↔ EffectiveOrderedMarkWindow y k a b := by
  unfold EffectiveOrderedMarkWindow EffectiveOrderedMarkPrefix
  constructor
  · rintro ⟨⟨h1,h2⟩,h3⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i hi; rw [← h i hi]; exact h1 i hi
    · intro i j hij hj
      rw [←h i (hij.trans hj),←h j hj]
      exact h2 i j hij hj
    · intro i hi
      rw [←h i hi]
      exact h3 i hi
  · rintro ⟨⟨h1,h2⟩,h3⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i hi; rw [h i hi]; exact h1 i hi
    · intro i j hij hj
      rw [h i (hij.trans hj),h j hj]
      exact h2 i j hij hj
    · intro i hi
      rw [h i hi]
      exact h3 i hi

def effectiveCompleteMarkPrefix {L k : ℕ} (x : Fin k→ℝ) (i : Fin L) : ℝ :=
  if h : i.val<k then x ⟨i.val,h⟩ else 0

theorem effective_complete_mark_prefix_measurable {L k : ℕ} (i : Fin L) :
    Measurable (fun x : Fin k→ℝ => effectiveCompleteMarkPrefix x i) := by
  unfold effectiveCompleteMarkPrefix
  split
  · exact measurable_pi_apply _
  · exact measurable_const

theorem effective_shared_mark_read_left_agrees {L : ℕ} (j : Fin L) (marks : Fin L→ℝ)
    (i : Fin L) (hi : i.val<j.val) :
    effectiveCompleteMarkPrefix (effectiveSharedMarkData j marks).1 i=marks i := by
  rw [effectiveCompleteMarkPrefix,dite_eq_left hi,effective_shared_mark_data_left]
  congr 1

theorem effective_shared_mark_read_right_agrees {L : ℕ} (j : Fin L) (marks : Fin L→ℝ)
    (i : Fin L) (hi : i.val<j.rev.val) :
    effectiveCompleteMarkPrefix (effectiveSharedMarkData j marks).2.2 i=marks i.rev := by
  rw [effectiveCompleteMarkPrefix,dite_eq_left hi,effective_shared_mark_data_right]
  congr 1

#print axioms effective_shared_mark_read_left_agrees
#print axioms effective_shared_mark_read_right_agrees
end
end JSP960.TrueFourCycle
