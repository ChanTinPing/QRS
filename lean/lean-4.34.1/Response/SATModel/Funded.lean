module

public import Response.SATModel.RowsCost
public import Response.SATModel.RowsTest
@[expose] public section

/-!
# Real positivity from the integer row witness

The only matrix check is `Poles.checked`. It uses the Lean kernel,
not an external eigensolver or a floating-point elimination.
-/
noncomputable section
namespace Response.SATModel.Field.Poles
open Finset

theorem ridge_symm (r : Ridge) (i j : ℕ) : r.matrix i j = r.matrix j i := by
  by_cases hi : i=j
  · rw [hi]
  have ht : top62 i j = top62 j i := envelope_tested.passive.symm _ _
  simp only [Ridge.matrix,Pi.add_apply,Pi.sub_apply,diag62,ite_eq_right hi,
    ite_eq_right (Ne.symm hi),Ridge.credit,Pi.smul_apply,tensor62,ht,smul_eq_mul]
  ring

theorem charged_sum {i : ℕ} (hi : i < 62) (k : ℕ) (hk : k ≤ 62) :
    (charged i k : ℝ) = (tariff i:ℝ) * ∑ j ∈ range k, |actual.matrix i j| * (bell j:ℝ) := by
  induction k with
  | zero => simp [charged]
  | succ k ih =>
    rw [charged,sum_range_succ]
    push_cast
    rw [ih (by omega),invoice_eq hi hk,abs_mul,abs_of_pos (tariff_pos hi)]
    ring

theorem funded (v : Line) : 0 ≤ face v actual.matrix := by
  apply fit_by_rows actual.matrix (fun i => (bell i:ℝ)) (ridge_symm actual)
  · intro i hi
    exact_mod_cast (comparisons i hi).1
  intro i hi
  have h : (charged i 62:ℝ) ≤ 2 * (invoiced i i:ℝ) * (bell i:ℝ) := by
    exact_mod_cast (comparisons i hi).2
  rw [charged_sum hi _ le_rfl,invoice_eq hi hi] at h
  apply (mul_le_mul_iff_right₀ (tariff_pos hi)).mp
  linarith only [h]

#print axioms funded
end Response.SATModel.Field.Poles
