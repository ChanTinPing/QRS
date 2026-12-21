module

public import TrueFourCycleEffectiveRepeatContraction
public import Mathlib.LinearAlgebra.Matrix.Trace
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Closing a repeated path with the actual mask letter retains it in
the outside loop. Rotating the trace makes both loop diagonals
explicit, without treating the repeated endpoints as independent. -/
theorem effective_closed_repeat_two_loop_formula (A L B C : Matrix I I ℝ) :
    (∑ i,∑ j,C j i*effectiveRepeatedVertexKernel A L B i j) =
      ∑ x,L x x*(B*C*A) x x := by
  let D : Matrix I I ℝ := diagonal (fun x=>L x x)
  have h₁ : (∑ i,∑ j,C j i*effectiveRepeatedVertexKernel A L B i j) =
      Matrix.trace (A*(D*(B*C))) := by
    unfold effectiveRepeatedVertexKernel Matrix.trace Matrix.diag
    rw [←Matrix.mul_assoc A D,←Matrix.mul_assoc (A*D) B C]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h₁,Matrix.trace_mul_comm,Matrix.mul_assoc]
  simp [Matrix.trace,Matrix.diag,Matrix.diagonal_mul,D,Matrix.mul_assoc]

theorem effective_closed_repeat_two_loop_bound (A L B C : Matrix I I ℝ)
    {d e : ℝ} (hd : 0≤d)
    (hL : ∀ x,|L x x|≤d) (hR : ∀ x,|(B*C*A) x x|≤e) :
    |∑ i,∑ j,C j i*effectiveRepeatedVertexKernel A L B i j|≤(Fintype.card I:ℝ)*d*e := by
  rw [effective_closed_repeat_two_loop_formula]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_mul]
  exact (Finset.sum_le_sum (g:=fun _ : I=>d*e)
    (fun x _=>mul_le_mul (hL x) (hR x) (abs_nonneg _) hd)).trans_eq
    (by simp [mul_assoc])

theorem effective_ordinary_closed_word_length_ge_two
    (L : List (Matrix I I ℝ)) (hne : L≠[]) (hDiag : ∀ M∈L,∀ i,M i i=0)
    (i : I) (hLive : L.prod i i≠0) : 2≤L.length := by
  cases L with
  | nil => exact (hne rfl).elim
  | cons t ts =>
    cases ts with
    | nil =>
      exact (hLive (by simpa using hDiag t (by simp) i)).elim
    | cons s ls => simp

#print axioms effective_closed_repeat_two_loop_formula
end
end JSP960.TrueFourCycle

