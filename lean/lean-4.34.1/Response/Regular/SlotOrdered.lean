module

public import Response.Regular.SlotLimit
@[expose] public section

open Real Finset Matrix
open scoped Matrix
noncomputable section
namespace Response.Regular.Slot
variable {J : Type} [Fintype J] [DecidableEq J]

def Ordered (r : J → ℕ) (M : Matrix J J ℝ) :=
  ∀ i j, r i ≤ r j → i ≠ j → M i j = 0

variable {M N : Matrix J J ℝ} {r : J → ℕ}

omit [Fintype J] [DecidableEq J] in
theorem Ordered.descend (h : Ordered r M) {i j : J} (e : M i j ≠ 0) : i = j ∨ r j < r i := by
  by_cases a : i = j
  · exact .inl a
  exact .inr (lt_of_not_ge (fun t => e (h i j t a)))

theorem Ordered.determinant (h : Ordered r M) :
    M.det = ∏ i, M i i := by
  rw [Matrix.det_apply,sum_eq_single (1 : Equiv.Perm J)]
  · simp
  · intro σ _ ne
    have e : ∃ i, σ i ≠ i ∧ r (σ i) ≤ r i := by
      by_contra! contra
      have strict : ∃ i, σ i ≠ i := by
        by_contra! he
        exact ne (Equiv.ext he)
      obtain ⟨i,hi⟩ := strict
      have dom (j) (_ : j ∈ (univ : Finset J)) : r j ≤ r (σ j) := by
        by_cases eq : σ j = j
        · rw [eq]
        exact (contra _ eq).le
      have u := sum_lt_sum dom ⟨i,mem_univ _,contra _ hi⟩
      exact u.ne (Equiv.sum_comp σ r).symm
    obtain ⟨i,hi,z⟩ := e
    rw [prod_eq_zero (f:=fun i => M (σ i) i) (mem_univ i) (h _ _ z hi),smul_zero]
  · simp

omit [Fintype J] in
theorem Ordered.shift (h : Ordered r M) (s : ℝ) : Ordered r (1-s • M) := by
  intro i j e n
  simp [n,h i j e n]

theorem Ordered.shift_det (h : Ordered r M) (s : ℝ) :
    (1-s • M).det = ∏ i, (1-s*M i i) := by
  rw [(h.shift s).determinant]
  simp

end Response.Regular.Slot
