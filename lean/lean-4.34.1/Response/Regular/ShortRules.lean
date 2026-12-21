module

public import Response.Regular.MeanCells
@[expose] public section

noncomputable section
namespace Response.Regular
variable {A B : Type*} {S : Finset A} {T : Finset B} {y : ℝ} {q : ℕ}
variable {f g : Finset A → Finset B → ℝ} {L R : ℝ}

theorem short_add (hy : 0 ≤ y) (u : subMean S T y (shortSq q f) ≤ L)
    (v : subMean S T y (shortSq q g) ≤ R) :
    subMean S T y (shortSq q (fun I J => f I J + g I J)) ≤ 2*(L+R) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add u v) (by norm_num : (0:ℝ) ≤ 2))
  rw [← subMean_add,← subMean_mul]
  refine subMean_mono hy fun I _ J _ => ?_
  unfold shortSq
  split
  next => nlinarith only [sq_nonneg (f I J - g I J)]
  next => simp

theorem short_mul (hy : 0 ≤ y) (a : ℝ) (u : subMean S T y (shortSq q f) ≤ L) :
    subMean S T y (shortSq q (fun I J => a*f I J)) ≤ a^2*L := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left u (sq_nonneg _))
  rw [← subMean_mul]
  refine subMean_mono hy fun I _ J _ => ?_
  unfold shortSq
  split <;> simp [mul_pow]

theorem short_all {K : Type*} [Fintype K] (hy : 0 ≤ y)
    (F : K → Finset A → Finset B → ℝ) (d : K → ℝ)
    (u : ∀ i, subMean S T y (shortSq q (F i)) ≤ d i) :
    subMean S T y (shortSq q (fun I J => ∑ i, F i I J)) ≤
      Fintype.card K * ∑ i, d i := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => u i) (Nat.cast_nonneg (Fintype.card K)))
  have e : (∑ i, subMean S T y (shortSq q (F i))) =
      subMean S T y (fun I J => ∑ i, shortSq q (F i) I J) := by
    unfold subMean
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  rw [e,← subMean_mul]
  refine subMean_mono hy fun I _ J _ => ?_
  unfold shortSq
  split
  next h =>
    simpa [h] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : K => (1:ℝ))
      (fun i => F i I J)
  next => simp

end Response.Regular
