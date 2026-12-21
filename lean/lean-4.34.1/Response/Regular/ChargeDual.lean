module

public import Response.Regular.StarSetCost
@[expose] public section

noncomputable section
namespace Response.Regular

theorem charge_dual {D L : Type*} [Fintype D] [Fintype L] [DecidableEq L]
    (π : D → L) (w : D → ℝ) (e : L → ℕ) {M : ℝ} (hm : 1 ≤ M) :
    ∃ u : L → ℝ, (∀ x, |u x| ≤ 1) ∧
      (∑ x, |fiber π w x| / M^(e x)) = ∑ b, w b * u (π b) := by
  let u := fun x => (if 0 ≤ fiber π w x then 1 else (-1:ℝ)) / M^(e x)
  refine ⟨u,fun x => ?_,?_⟩
  · have h := one_le_pow₀ hm (n := e x)
    unfold u
    rw [abs_div,abs_of_nonneg (show 0 ≤ M^(e x) by linarith)]
    split <;> simp only [abs_neg,abs_one] <;> exact div_le_self (by norm_num) h
  · rw [integrate_fiber]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold u
    split
    next h => rw [abs_of_nonneg h,← mul_div_assoc,mul_one]
    next h => rw [abs_of_neg (lt_of_not_ge h),← mul_div_assoc,mul_neg_one]

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def selectedLine (I : Finset A) (f : A × B → ℝ) :=
  ∑ i ∈ I, |∑ j, f (i,j)|

def selectedColumn (J : Finset B) (f : A × B → ℝ) :=
  ∑ j ∈ J, |∑ i, f (i,j)|

def selectedCells (I : Finset A) (J : Finset B) (f : A × B → ℝ) :=
  ∑ i ∈ I, ∑ j ∈ J, |f (i,j)|

omit [DecidableEq B] in
theorem selected_line_bound (I : Finset A) (f : A × B → ℝ) (u : A → ℝ)
    (m : ∀ i, |u i| ≤ 1) :
    |∑ x : A × B, if x.1 ∈ I then f x*u x.1 else 0| ≤ selectedLine I f := by
  rw [Fintype.sum_prod_type]
  simp only [← Finset.ite_sum_zero,← Finset.sum_mul,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (m i)

omit [DecidableEq A] in
theorem selected_column_bound (J : Finset B) (f : A × B → ℝ) (u : B → ℝ)
    (m : ∀ j, |u j| ≤ 1) :
    |∑ x : A × B, if x.2 ∈ J then f x*u x.2 else 0| ≤ selectedColumn J f := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simpa only [Fintype.sum_prod_type,selectedLine,selectedColumn] using
    selected_line_bound J (fun x : B × A => f (x.2,x.1)) u m

theorem selected_cells_bound (I : Finset A) (J : Finset B) (f : A × B → ℝ)
    (u : A × B → ℝ) (m : ∀ x, |u x| ≤ 1) :
    |∑ x : A × B, if x.1 ∈ I ∧ x.2 ∈ J then f x*u x else 0| ≤ selectedCells I J f := by
  rw [Fintype.sum_prod_type]
  have e (i : A) : (∑ j : B, if i ∈ I ∧ j ∈ J then f (i,j)*u (i,j) else 0) =
      if i ∈ I then ∑ j ∈ J, f (i,j)*u (i,j) else 0 := by
    by_cases h : i ∈ I
    · simp [h]
    · simp [h]
  simp only [e,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (m _)

end Response.Regular
