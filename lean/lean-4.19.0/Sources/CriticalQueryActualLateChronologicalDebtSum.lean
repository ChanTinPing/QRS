module

public import CriticalQueryActualLateChronologicalRowMarginal
@[expose] public section

namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample Poissonization
noncomputable section
variable {C X : Type*} [Fintype X]

omit [Fintype X] in
theorem frozen_snoc_path_at_lt (n : ℕ) (p : Path C n) (a : C) (i : Fin n) :
    frozenPathAt (n+1) (snocMarkPath n p a) i.castSucc=frozenPathAt n p i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j=>?_) i
    · rfl
    · change frozenPathAt (n+1) (snocMarkPath n p.2 a) j.castSucc=frozenPathAt n p.2 j
      exact ih p.2 j

omit [Fintype X] in
theorem frozen_snoc_path_at_last (n : ℕ) (p : Path C n) (a : C) :
    frozenPathAt (n+1) (snocMarkPath n p a) (Fin.last n)=a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : Fin.last (n+1)=(Fin.last n).succ := Fin.ext rfl
    rw [he]
    exact ih p.2

omit [Fintype X] in
theorem chronological_count_path_at (c : ℕ→C) (n : ℕ) (i : Fin n) :
    frozenPathAt n (chronologicalFixedCounts c n) i=c i.val := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j=>?_) i
    · exact frozen_snoc_path_at_last n (chronologicalFixedCounts c n) (c n)
    · change frozenPathAt (n+1) (snocMarkPath n (chronologicalFixedCounts c n) (c n)) j.castSucc=c j.val
      rw [frozen_snoc_path_at_lt]
      exact ih j

theorem fixed_count_mark_debt_add
    (M : List (C×X)→C→FiniteLaw X) (B D : List (C×X)→C→ℝ)
    (n : ℕ) (h : List (C×X)) (c : Path C n) :
    fixedCountExpectedMarkDebt M B n h c+fixedCountExpectedMarkDebt M D n h c=
      fixedCountExpectedMarkDebt M (fun H a=>B H a+D H a) n h c := by
  induction n generalizing h with
  | zero => simp [fixedCountExpectedMarkDebt]
  | succ n ih =>
    simp only [fixedCountExpectedMarkDebt,pathMean]
    simp_rw [←ih,mul_add,sum_add_distrib]
    ring

theorem fixed_count_calendar_debt_by_prefixes
    (M : List (C×X)→C→FiniteLaw X) (B : List (C×X)→C→ℝ)
    (h : List (C×X)) (c : ℕ→C) (n : ℕ) (e : ℕ→ℝ)
    (he : ∀ k<n,pathMean (fixedCountExplicitUpdates M k h (chronologicalFixedCounts c k))
      (fun w=>B (finalHistory k h (zipCountLabels k (chronologicalFixedCounts c k) w)) (c k))≤e k) :
    fixedCountExpectedMarkDebt M B n h (chronologicalFixedCounts c n)≤∑ k∈range n,e k := by
  rw [←Fin.sum_univ_eq_sum_range]
  apply fixed_count_mark_debt_of_expected_rows M B n h (chronologicalFixedCounts c n) (fun i=>e i.val)
  intro i
  rw [chronological_count_path_at]
  rw [actual_frozen_physical_row_expectation_prefix M (fun H=>B H (c i.val)) n i.val i.isLt.le h
    (chronologicalFixedCounts c n),chronological_fixed_counts_take]
  exact he i.val i.isLt

#print axioms fixed_count_calendar_debt_by_prefixes
end
end JSP960.CriticalQuery.Predictable

