module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open scoped BigOperators

noncomputable section

theorem effective_matrix_mul_abs_le_sum {V : Type*} [Fintype V]
    (A B : Matrix V V ℝ) (i j : V) :
    |(A*B) i j| ≤ ∑ k,|A i k| * |B k j| := by
  rw [Matrix.mul_apply]
  simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun k=>A i k * B k j) univ

theorem effective_matrix_flat_mul_col {V : Type*} [Fintype V]
    (A B : Matrix V V ℝ) {a b : ℝ}
    (ha : 0≤a) (hA : ∀ i j,|A i j|≤a)
    (hB : ∀ j,∑ i, |B i j| ≤ b) :
    ∀ i j,|(A*B) i j|≤a*b := by
  intro i j
  calc
    |(A*B) i j| ≤ ∑ k,|A i k| * |B k j| := effective_matrix_mul_abs_le_sum A B i j
    _ ≤ ∑ k, a*|B k j| := sum_le_sum (fun k _=>mul_le_mul_of_nonneg_right (hA i k) (abs_nonneg _))
    _ = a*(∑ k,|B k j|) := (mul_sum _ _ _).symm
    _ ≤ a*b := mul_le_mul_of_nonneg_left (hB j) ha

theorem effective_matrix_row_mul_flat {V : Type*} [Fintype V]
    (A B : Matrix V V ℝ) {a b : ℝ}
    (hb : 0≤b) (hA : ∀ i,∑ j, |A i j| ≤ a)
    (hB : ∀ i j,|B i j|≤b) :
    ∀ i j,|(A*B) i j|≤a*b := by
  intro i j
  calc
    |(A*B) i j| ≤ ∑ k,|A i k| * |B k j| := effective_matrix_mul_abs_le_sum A B i j
    _ ≤ ∑ k, |A i k| * b := sum_le_sum (fun k _=>mul_le_mul_of_nonneg_left (hB k j) (abs_nonneg _))
    _ = (∑ k,|A i k|)*b := (sum_mul _ _ _).symm
    _ ≤ a*b := mul_le_mul_of_nonneg_right (hA i) hb

/-- Either anchor arm may provide the flat entry; the other arm and the
meeting only use the respective row/column budgets. -/
theorem effective_resolved_meeting_entry_recovered {V : Type*} [Fintype V]
    (A C B : Matrix V V ℝ) {q w p : ℝ} (hq : 0≤q) (hw : 0≤w)
    (h : ((∀ i j,|A i j|≤q) ∧ (∀ j,∑ i,|C i j|≤w) ∧ (∀ j,∑ i,|B i j|≤p)) ∨
        ((∀ i,∑ j,|A i j|≤p) ∧ (∀ i,∑ j,|C i j|≤w) ∧ (∀ i j,|B i j|≤q))) :
    ∀ i j,|(A*C*B) i j|≤p*q*w := by
  intro i j
  rcases h with ⟨hA,hC,hB⟩|⟨hA,hC,hB⟩
  · have hAC := effective_matrix_flat_mul_col A C hq hA hC
    simpa [mul_assoc,mul_left_comm,mul_comm] using
      effective_matrix_flat_mul_col (A*C) B (mul_nonneg hq hw) hAC hB i j
  · rw [mul_assoc]
    have hCB := effective_matrix_row_mul_flat C B hq hC hB
    simpa [mul_assoc,mul_left_comm,mul_comm] using
      effective_matrix_row_mul_flat A (C*B) (mul_nonneg hw hq) hA hCB i j

#print axioms effective_resolved_meeting_entry_recovered
end
end JSP960.TrueFourCycle
