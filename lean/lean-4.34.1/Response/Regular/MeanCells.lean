module

public import Response.Regular.CellWeight
public import Response.Regular.PricedGradients
@[expose] public section

noncomputable section
namespace Response.Regular
variable {A B : Type*} {y : ℝ}

def shortSq (q : ℕ) (f : Finset A → Finset B → ℝ) (I : Finset A) (J : Finset B) :=
  if I.card+J.card ≤ q then (f I J)^2 else 0

theorem mean_line_sq [DecidableEq A] (S : Finset A) (T : Finset B) (hy : 0 ≤ y)
    [Fintype B] (v : A × B → ℝ) (q : ℕ) :
    subMean S T y (shortSq q (fun I _ => selectedLine I v)) ≤
      q * (subMass S T y * (y * ∑ i ∈ S, (∑ j, v (i,j))^2)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (row_weight S T hy (fun i => (∑ j, v (i,j))^2) (fun i => sq_nonneg _)) (Nat.cast_nonneg q))
  rw [← subMean_mul]
  refine subMean_mono hy fun I _ J _ => ?_
  unfold shortSq
  split
  next h =>
    exact sum_sq_bound I (fun i => ∑ j, v (i,j))
      (Nat.cast_le.mpr (Nat.le_trans (Nat.le_add_right _ _) h))
  next => exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem mean_col_sq [DecidableEq B] (S : Finset A) (T : Finset B) (hy : 0 ≤ y)
    [Fintype A] (v : A × B → ℝ) (q : ℕ) :
    subMean S T y (shortSq q (fun _ J => selectedColumn J v)) ≤
      q * (subMass S T y * (y * ∑ j ∈ T, (∑ i, v (i,j))^2)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (col_weight S T hy (fun j => (∑ i, v (i,j))^2) (fun j => sq_nonneg _)) (Nat.cast_nonneg q))
  rw [← subMean_mul]
  refine subMean_mono hy fun I _ J _ => ?_
  unfold shortSq
  split
  next h =>
    exact sum_sq_bound J (fun j => ∑ i, v (i,j))
      (Nat.cast_le.mpr (Nat.le_trans (Nat.le_add_left _ _) h))
  next => exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem mean_cells_sq [DecidableEq A] [DecidableEq B]
    (S : Finset A) (T : Finset B) (hy : 0 ≤ y) (v : A × B → ℝ) (q : ℕ) :
    subMean S T y (shortSq q (fun I J => selectedCells I J v)) ≤
      (q:ℝ)^2 * (subMass S T y * (y^2 * ∑ i ∈ S, ∑ j ∈ T, (v (i,j))^2)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (cell_weight S T hy (fun i j => (v (i,j))^2) (fun _ _ => sq_nonneg _)) (sq_nonneg _))
  rw [← subMean_mul]
  refine subMean_mono hy fun I _ J _ => ?_
  unfold shortSq
  split
  next h =>
    have c : (↑(I ×ˢ J).card:ℝ) ≤ (q:ℝ)^2 := by
      rw [Finset.card_product,Nat.cast_mul,sq]
      exact mul_le_mul (Nat.cast_le.mpr (by omega)) (Nat.cast_le.mpr (by omega))
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    simpa only [Finset.sum_product,selectedCells] using sum_sq_bound (I ×ˢ J) v c
  next => exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)

end Response.Regular
