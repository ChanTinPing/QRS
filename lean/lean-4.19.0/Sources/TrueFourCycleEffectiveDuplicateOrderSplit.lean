module

public import TrueFourCycleEffectiveDuplicatePhaseTotal
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset Set
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem effective_ordered_append_window_iff {p q : ℕ} (x : Fin p→ℝ) (y : Fin q→ℝ)
    (a b : ℝ) :
    EffectiveOrderedMarkWindow (Fin.append x y) (p+q) a b ↔
      EffectiveOrderedMarkWindow x p a b ∧ EffectiveOrderedMarkWindow y q a b ∧
        ∀ i j,y j<x i := by
  unfold EffectiveOrderedMarkWindow EffectiveOrderedMarkPrefix
  constructor
  · rintro ⟨⟨hUp,hOrd⟩,hLow⟩
    refine ⟨⟨⟨?_,?_⟩,?_⟩,⟨⟨?_,?_⟩,?_⟩,?_⟩
    · intro i _
      simpa using hUp (Fin.castAdd q i) (Fin.isLt _)
    · intro i j hij _
      simpa using hOrd (Fin.castAdd q i) (Fin.castAdd q j) hij (Fin.isLt _)
    · intro i _
      simpa using hLow (Fin.castAdd q i) (Fin.isLt _)
    · intro j _
      simpa using hUp (Fin.natAdd p j) (Fin.isLt _)
    · intro i j hij _
      have hh : (Fin.natAdd p i).val<(Fin.natAdd p j).val := by
        change p+i.val<p+j.val
        omega
      simpa using hOrd (Fin.natAdd p i) (Fin.natAdd p j) hh (Fin.isLt _)
    · intro j _
      simpa using hLow (Fin.natAdd p j) (Fin.isLt _)
    · intro i j
      have hh : (Fin.castAdd q i).val<(Fin.natAdd p j).val := by
        change i.val<p+j.val
        omega
      simpa using hOrd (Fin.castAdd q i) (Fin.natAdd p j) hh (Fin.isLt _)
  · rintro ⟨⟨⟨haX,hOX⟩,hbX⟩,⟨⟨haY,hOY⟩,hbY⟩,hXY⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i _
      induction i using Fin.addCases with
      | left i => simpa using haX i i.isLt
      | right i => simpa using haY i i.isLt
    · intro i j hij _
      induction i using Fin.addCases with
      | left i =>
        induction j using Fin.addCases with
        | left j => simpa using hOX i j hij j.isLt
        | right j => simpa using hXY i j
      | right i =>
        induction j using Fin.addCases with
        | left j => change p+i.val<j.val at hij; omega
        | right j =>
          have hh : i.val<j.val := by
            change p+i.val<p+j.val at hij
            omega
          simpa using hOY i j hh j.isLt
    · intro i _
      induction i using Fin.addCases with
      | left i => simpa using hbX i i.isLt
      | right i => simpa using hbY i i.isLt

theorem effective_append_nonnegative_weight_domination {p q : ℕ}
    (x : Fin p→ℝ) (y : Fin q→ℝ) (a b P Q : ℝ) (hP : 0≤P) (hQ : 0≤Q) :
    (if EffectiveOrderedMarkWindow (Fin.append x y) (p+q) a b then P*Q else 0) ≤
      (if EffectiveOrderedMarkWindow x p a b then P else 0) *
      (if EffectiveOrderedMarkWindow y q a b then Q else 0) := by
  classical
  by_cases h : EffectiveOrderedMarkWindow (Fin.append x y) (p+q) a b
  · obtain ⟨h1,h2,_⟩ := (effective_ordered_append_window_iff x y a b).mp h
    simp [h,h1,h2]
  · rw [ite_eq_right h]
    exact mul_nonneg (by split <;> positivity) (by split <;> positivity)

#print axioms effective_ordered_append_window_iff
#print axioms effective_append_nonnegative_weight_domination
end
end JSP960.TrueFourCycle
