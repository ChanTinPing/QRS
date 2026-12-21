module

public import Response.SATModel.RankTwo
@[expose] public section

/-!
# A scale-invariant finite positive-form certificate

Absolute values are applied only after subtracting the rank-two
correction. The diagonal is included in the row sums and therefore
appears twice in the test. Intrinsic inputs only.
-/
noncomputable section
namespace Response.SATModel.Field
open Finset

theorem diagonal_credit (X Y A : ℝ) : -(X^2+Y^2)*|A| ≤ 2*X*Y*A := by
  rcases le_total A 0 with hu|hu
  · rw [abs_of_nonpos hu]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (X-Y)) hu]
  · rw [abs_of_nonneg hu]
    nlinarith only [mul_nonneg (sq_nonneg (X+Y)) hu]

theorem fit_by_rows (U : Matrix62) (w : Line) (hs : ∀ i j, U i j = U j i)
    (hw : ∀ i < 62, 0 < w i)
    (hr : ∀ i < 62, ∑ j ∈ range 62, |U i j| *w j ≤ 2*U i i*w i)
    (v : Line) : 0 ≤ face v U := by
  let A (i j : ℕ) := (v i / w i)^2 * w i * (|U i j| * w j) -
    (if i=j then 2*v i^2*U i i else 0)
  have hrow (i : ℕ) (hi : i ∈ range 62) : ∑ j ∈ range 62,A i j ≤ 0 := by
    have hp := hw i (mem_range.mp hi)
    simp only [A,sum_sub_distrib,←mul_sum,sum_ite_eq,ite_eq_left hi,sub_nonpos]
    apply (mul_le_mul_of_nonneg_left (hr i (mem_range.mp hi)) (by positivity : 0 ≤ (v i/w i)^2*w i)).trans
    apply le_of_eq
    field_simp
  have hpair (i : ℕ) (hi : i ∈ range 62) (j : ℕ) (hj : j ∈ range 62) :
      -(A i j + A j i) ≤ 2 * (v i * v j * U i j) := by
    have hp := hw i (mem_range.mp hi)
    have hq := hw j (mem_range.mp hj)
    by_cases hij : i=j
    · subst j
      simp only [A,ite_true]
      have he : (v i/w i)^2 * w i * (|U i i| *w i) = v i^2 * |U i i| := by field_simp
      rw [he]
      nlinarith only [mul_le_mul_of_nonneg_left (le_abs_self (U i i)) (sq_nonneg (v i))]
    simp only [A,ite_eq_right hij,ite_eq_right (Ne.symm hij),sub_zero,← hs i j]
    have h := mul_le_mul_of_nonneg_right (diagonal_credit (v i/w i) (v j/w j) (U i j))
      (mul_pos hp hq).le
    convert h using 1 <;> field_simp
  have hi := sum_le_sum (s := range 62) fun i hi =>
    sum_le_sum (s := range 62) fun j hj => hpair i hi j hj
  simp only [sum_neg_distrib,sum_add_distrib,←mul_sum] at hi
  rw [sum_comm (s := range 62) (t := range 62) (f := fun i j => A j i)] at hi
  have hn := sum_nonpos (s := range 62) hrow
  unfold face
  linarith only [hn,hi]

#print axioms fit_by_rows
end Response.SATModel.Field
