module

public import Response.Regular.SlotOrdered
public import Mathlib.LinearAlgebra.Matrix.Kronecker
@[expose] public section

open Real Finset Matrix
open scoped Matrix Kronecker
noncomputable section
namespace Response.Regular.Slot
variable {J : Type} [Fintype J] [DecidableEq J]

variable {M N : Matrix J J ℝ} {r : J → ℕ}

omit [DecidableEq J] in
theorem Ordered.multiply (a : Ordered r M) (b : Ordered r N) : Ordered r (M*N) := by
  intro i j h ne
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun k _ => ?_
  by_contra ht
  rcases a.descend (left_ne_zero_of_mul ht) with e|e
  · subst k
    exact (right_ne_zero_of_mul ht) (b _ _ h ne)
  rcases b.descend (right_ne_zero_of_mul ht) with f|f
  · subst k
    omega
  omega

omit [DecidableEq J] in
theorem Ordered.diagonal (a : Ordered r M) (b : Ordered r N) (i : J) :
    (M*N) i i = M i i * N i i := by
  rw [Matrix.mul_apply,sum_eq_single i]
  · intro j _ ne
    rcases le_total (r i) (r j) with h|h
    · rw [a _ _ h (Ne.symm ne),zero_mul]
    rw [b _ _ h ne,mul_zero]
  · simp

theorem Ordered.powers (a : Ordered r M) (n : ℕ) :
    Ordered r (M^n) ∧ ∀ i, (M^n) i i = M i i ^ n := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact ⟨fun i j _ h => by simp [h],by simp⟩
  | succ n ih =>
    rw [pow_succ]
    exact ⟨ih.1.multiply a,fun i => by rw [ih.1.diagonal a,ih.2,pow_succ]⟩

omit [DecidableEq J] [Fintype J] in
theorem Ordered.tensor (a : Ordered r M) :
    Ordered (fun i : J × J => r i.1 + r i.2) (M ⊗ₖ M) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h ne
  rw [kronecker_apply]
  by_contra e
  have x := a.descend (left_ne_zero_of_mul e)
  have y := a.descend (right_ne_zero_of_mul e)
  change r i + r j ≤ r k + r l at h
  rcases x with x|x <;> rcases y with y|y
  · exact ne (Prod.ext x y)
  · rw [x] at h; omega
  · rw [y] at h; omega
  omega

end Response.Regular.Slot
