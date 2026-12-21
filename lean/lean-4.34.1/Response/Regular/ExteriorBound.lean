module

public import Response.Regular.ChargeDual
@[expose] public section

noncomputable section
namespace Response.Regular
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem exterior_bound (I : Finset A) (J : Finset B) (f : A × B → ℝ)
    (n : ∑ x, f x = 0) :
    |∑ x : A × B, if x.1 ∈ I ∨ x.2 ∈ J then 0 else f x| ≤
      selectedLine I f + selectedColumn J f + selectedCells I J f := by
  have e : (∑ x : A × B, if x.1 ∈ I ∨ x.2 ∈ J then 0 else f x) =
      (∑ x, f x) - ((∑ x : A × B, if x.1 ∈ I then f x*1 else 0) +
        (∑ x : A × B, if x.2 ∈ J then f x*1 else 0) -
        ∑ x : A × B, if x.1 ∈ I ∧ x.2 ∈ J then f x*1 else 0) := by
    rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : x.1 ∈ I <;> by_cases k : x.2 ∈ J <;> simp [h,k]
  rw [e,n,zero_sub,abs_neg]
  have row := selected_line_bound I f (fun _ : A => (1 : ℝ)) (fun _ => abs_one.le)
  have col := selected_column_bound J f (fun _ : B => (1 : ℝ)) (fun _ => abs_one.le)
  have cell := selected_cells_bound I J f (fun _ : A × B => (1 : ℝ)) (fun _ => abs_one.le)
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add row col)) cell)

theorem selected_row_only (I : Finset A) (J : Finset B) (f : A × B → ℝ)
    (u : A → ℝ) (m : ∀ i, |u i| ≤ 1) :
    |∑ x : A × B, if x.1 ∈ I ∧ x.2 ∉ J then f x*u x.1 else 0| ≤
      selectedLine I f + selectedCells I J f := by
  have e : (∑ x : A × B, if x.1 ∈ I ∧ x.2 ∉ J then f x*u x.1 else 0) =
      (∑ x : A × B, if x.1 ∈ I then f x*u x.1 else 0) -
      ∑ x : A × B, if x.1 ∈ I ∧ x.2 ∈ J then f x*u x.1 else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : x.1 ∈ I <;> by_cases k : x.2 ∈ J <;> simp [h,k]
  rw [e]
  exact (abs_sub _ _).trans (add_le_add (selected_line_bound I f u m)
    (selected_cells_bound I J f (fun x => u x.1) (fun x => m _)))

theorem selected_col_only (I : Finset A) (J : Finset B) (f : A × B → ℝ)
    (u : B → ℝ) (m : ∀ j, |u j| ≤ 1) :
    |∑ x : A × B, if x.2 ∈ J ∧ x.1 ∉ I then f x*u x.2 else 0| ≤
      selectedColumn J f + selectedCells I J f := by
  have e : (∑ x : A × B, if x.2 ∈ J ∧ x.1 ∉ I then f x*u x.2 else 0) =
      (∑ x : A × B, if x.2 ∈ J then f x*u x.2 else 0) -
      ∑ x : A × B, if x.1 ∈ I ∧ x.2 ∈ J then f x*u x.2 else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : x.1 ∈ I <;> by_cases k : x.2 ∈ J <;> simp [h,k]
  rw [e]
  exact (abs_sub _ _).trans (add_le_add (selected_column_bound J f u m)
    (selected_cells_bound I J f (fun x => u x.2) (fun x => m _)))

end Response.Regular
