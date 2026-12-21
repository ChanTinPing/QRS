module

public import TrueFourCycleEffectiveMeetingMatrixRecovered
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V]

def effectiveDuplicateKernel (A B : Matrix V V ℝ) : Matrix V V ℝ :=
  fun i j=>A i j*B j i

/-- A repeated factor in two independent arrays is traversed once in
each orientation. The pointwise cap of one pays the extra 1/h and the
row/column of the other retains the baseline positive kernel budget. -/
theorem effective_duplicate_row_col_budget (A B : Matrix V V ℝ) {q p : ℝ}
    (hq : 0≤q)
    (hA : ∀ i j,|A i j|≤q)
    (hRowB : ∀ i,∑ j,|B i j|≤p)
    (hColB : ∀ j,∑ i,|B i j|≤p) :
    (∀ i,∑ j,|effectiveDuplicateKernel A B i j|≤q*p) ∧
    (∀ j,∑ i,|effectiveDuplicateKernel A B i j|≤q*p) := by
  constructor
  · intro i
    calc
      _ ≤ ∑ j,q*|B j i| := by
        apply sum_le_sum
        intro j _
        rw [effectiveDuplicateKernel,abs_mul]
        exact mul_le_mul_of_nonneg_right (hA i j) (abs_nonneg _)
      _ = q*(∑ j,|B j i|) := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hColB i) hq
  · intro j
    calc
      _ ≤ ∑ i,q*|B j i| := by
        apply sum_le_sum
        intro i _
        rw [effectiveDuplicateKernel,abs_mul]
        exact mul_le_mul_of_nonneg_right (hA i j) (abs_nonneg _)
      _ = q*(∑ i,|B j i|) := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hRowB j) hq

theorem effective_row_budget_matrix_mul (A B : Matrix V V ℝ) {a b : ℝ} (hb : 0≤b)
    (hA : ∀ i,∑ j,|A i j|≤a) (hB : ∀ i,∑ j,|B i j|≤b) :
    ∀ i,∑ j,|(A*B) i j|≤a*b := by
  intro i
  calc
    _ ≤ ∑ j,∑ k,|A i k| * |B k j| := sum_le_sum fun j _=>effective_matrix_mul_abs_le_sum A B i j
    _ = ∑ k,|A i k| * (∑ j,|B k j|) := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ k,|A i k| * b := sum_le_sum fun k _=>mul_le_mul_of_nonneg_left (hB k) (abs_nonneg _)
    _ = (∑ k,|A i k|) * b := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (hA i) hb

theorem effective_column_budget_matrix_mul (A B : Matrix V V ℝ) {a b : ℝ} (ha : 0≤a)
    (hA : ∀ j,∑ i,|A i j|≤a) (hB : ∀ j,∑ i,|B i j|≤b) :
    ∀ j,∑ i,|(A*B) i j|≤a*b := by
  intro j
  calc
    _ ≤ ∑ i,∑ k,|A i k| * |B k j| := sum_le_sum fun i _=>effective_matrix_mul_abs_le_sum A B i j
    _ = ∑ k,(∑ i,|A i k|)*|B k j| := by rw [sum_comm]; simp only [sum_mul]
    _ ≤ ∑ k,a * |B k j| := sum_le_sum fun k _=>mul_le_mul_of_nonneg_right (hA k) (abs_nonneg _)
    _ = a*(∑ k,|B k j|) := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hB j) ha

#print axioms effective_duplicate_row_col_budget
#print axioms effective_row_budget_matrix_mul
#print axioms effective_column_budget_matrix_mul
end
end JSP960.TrueFourCycle
