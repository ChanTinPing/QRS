module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic
@[expose] public section

namespace JSP960.TrueFourCycle
open scoped BigOperators

/-- Telescoping from a genuine intermediate accepted index, with no reset
of the observable. The signed term is kept as a signed sum. -/
theorem off_signed_path_ledger (a L : ℕ) (V D U : ℕ → ℝ)
    (h : ∀ j < L, V (a+j+1) - V (a+j) = D j + U j) :
    V (a+L) = V a + (∑ j ∈ Finset.range L, D j) + (∑ j ∈ Finset.range L, U j) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hPrev := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have hLast := h L (Nat.lt_succ_self L)
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    change V (a+L+1) = V a + ((∑ j ∈ Finset.range L, D j)+D L) +
      ((∑ j ∈ Finset.range L, U j)+U L)
    linarith only [hPrev,hLast]

/-- A one-sided private baseline bound pays signed drift only after
its own cancellation, plus absolute Taylor costs and the stopped
martingale. Recenter once, at the terminal index of this ledger. -/
theorem off_signed_path_to_forecast
    (a L : ℕ) (V D U R : ℕ → ℝ) (J M A B C E : ℝ)
    (hStep : ∀ j<L, V (a+j+1)-V (a+j) = D j + (U j+R j))
    (hStart : -A≤V a)
    (hDrift : -B≤∑ j ∈ Finset.range L,D j)
    (hMart : -C≤∑ j ∈ Finset.range L,U j)
    (hTail : ∑ j ∈ Finset.range L,|R j|≤E)
    (hCenter : V (a+L)-M≤J) :
    -(A+B+C+E+M)≤J := by
  have hR : -(∑ j ∈ Finset.range L, |R j|) ≤ ∑ j ∈ Finset.range L,R j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j _ => neg_abs_le (R j)
  have hSum := off_signed_path_ledger a L V D (fun j => U j+R j) hStep
  rw [Finset.sum_add_distrib] at hSum
  linarith only [hStart,hDrift,hMart,hTail,hCenter,hR,hSum]

end JSP960.TrueFourCycle
