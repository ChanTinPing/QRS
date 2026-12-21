module

public import TrueFourCycleIndependentOffSignedPathLedger
public import Mathlib.Tactic
@[expose] public section

namespace JSP960.TrueFourCycle
open scoped BigOperators

/-- Exact accepted grid. In particular a term 1/h with
h = N (m/m0)^2 is paid using only the final remaining mass. -/
theorem off_accepted_inverse_square_telescope (m : ℝ) (L : ℕ)
    (h : 0 < m-3*(L:ℝ)) :
    (∑ j ∈ Finset.range L, (m-3*(j:ℝ))⁻¹ ^ 2) ≤
      ((m-3*(L:ℝ))⁻¹-m⁻¹)/3 := by
  induction L with
  | zero => simp
  | succ L ih =>
    have ha : m-3*((L+1:ℕ):ℝ) = (m-3*(L:ℝ))-3 := by push_cast; ring
    rw [ha] at h ⊢
    let x := m-3*(L:ℝ)
    have hx : 0<x := by dsimp [x]; linarith
    have hy : 0<x-3 := h
    have hStep : x⁻¹ ^ 2 ≤ ((x-3)⁻¹-x⁻¹)/3 := by
      have ht : (0:ℝ) < x^2*(x-3)*3 := by positivity
      refine le_of_mul_le_mul_right ?_ ht
      have hLeft : x⁻¹ ^ 2 * (x^2*(x-3)*3) = 3*(x-3) := by
        field_simp [hx.ne']
        ring
      have hRight : ((x-3)⁻¹-x⁻¹)/3 * (x^2*(x-3)*3) = 3*x := by
        field_simp [hx.ne',hy.ne']
        ring
      rw [hLeft,hRight]
      linarith
    rw [Finset.sum_range_succ]
    have hI := ih hx
    change (∑ j ∈ Finset.range L, (m-3*(j:ℝ))⁻¹ ^ 2) + x⁻¹ ^ 2 ≤
      ((x-3)⁻¹-m⁻¹)/3
    change (∑ j ∈ Finset.range L, (m-3*(j:ℝ))⁻¹ ^ 2) ≤ (x⁻¹-m⁻¹)/3 at hI
    linarith only [hI,hStep]

#print axioms off_accepted_inverse_square_telescope
end JSP960.TrueFourCycle
