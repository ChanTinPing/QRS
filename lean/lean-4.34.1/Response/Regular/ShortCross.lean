module

public import Response.Regular.ShortRules
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {A B : Type*} {y : ℝ}
variable {S : Finset A} {T : Finset B}

def shortCross (q : ℕ) (f g : Finset A → Finset B → ℝ) (I : Finset A) (J : Finset B) :=
  if I.card+J.card ≤ q then f I J*g I J else 0

theorem short_cross {q : ℕ} {f g : Finset A → Finset B → ℝ} (hy : 0 ≤ y) {L R : ℝ}
    (l : subMean S T y (shortSq q f) ≤ L) (r : subMean S T y (shortSq q g) ≤ R) :
    subMean S T y (shortCross q f g) ≤ √(L*R) := by
  let F := fun (h : Finset A → Finset B → ℝ) (x : Finset A × Finset B) =>
    if x.1.card + x.2.card ≤ q then √(y^(x.1.card+x.2.card))*h x.1 x.2 else 0
  let U := S.powerset ×ˢ T.powerset
  have e (h : Finset A → Finset B → ℝ) :
      (∑ x ∈ U, (F h x)^2) = subMean S T y (shortSq q h) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    simp only [F,shortSq]
    split <;> simp [mul_pow,sq_sqrt (pow_nonneg hy _)]
  have p : (∑ x ∈ U, F f x * F g x) = subMean S T y (shortCross q f g) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    simp only [F,shortCross]
    split
    next => rw [mul_mul_mul_comm,← sq,sq_sqrt (pow_nonneg hy _)]
    next => simp
  have a := (e f).trans_le l
  have b := (e g).trans_le r
  have n (h) : 0 ≤ ∑ x ∈ U, (F h x)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have z := (Finset.sum_mul_sq_le_sq_mul_sq U (F f) (F g)).trans
    (mul_le_mul a b (n g) ((n f).trans a))
  rw [p] at z
  exact (le_abs_self _).trans (by rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt z)

end Response.Regular
