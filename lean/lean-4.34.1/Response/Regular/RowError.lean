module

public import Response.Regular.WeightedRows
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

variable {B : Type*} [Fintype B] {H J : B → B → ℝ}

/-- A null row has empirical density zero. The weighted energy is
independent of the convention on such rows. -/
def rowError (H J : B → B → ℝ) (a : B) :=
  ∑ b, (√(H a b / out H a)-√(J a b*out H b))^2

theorem row_error_bound (pos : ∀ a b, 0 ≤ H a b) (jp : ∀ a b, 0 ≤ J a b)
    (cap : ∀ a b, J a b ≤ 2) (n : ∑ a, out H a = 1) (a : B) :
    0 ≤ rowError H J a ∧ rowError H J a ≤ 3 := by
  have r := out_nn pos
  refine ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _,?_⟩
  have cell (b) : (√(H a b / out H a)-√(J a b*out H b))^2 ≤
      H a b / out H a + 2*out H b := by
    have x := div_nonneg (pos a b) (r a)
    have y := mul_nonneg (jp a b) (r b)
    nlinarith only [sq_sqrt x,sq_sqrt y,mul_nonneg (sqrt_nonneg (H a b / out H a))
      (sqrt_nonneg (J a b*out H b)),mul_le_mul_of_nonneg_right (cap a b) (r b)]
  refine le_trans (Finset.sum_le_sum fun b _ => cell b) ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,n]
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  change out H a * (out H a)⁻¹ + 2*1 ≤ 3
  by_cases h : out H a = 0
  · norm_num [h]
  · rw [mul_inv_cancel₀ h]; norm_num

theorem energy_rows (pos : ∀ a b, 0 ≤ H a b) (J : B → B → ℝ) :
    (∑ a, out H a * rowError H J a) = gapEnergy H J := by
  have r := out_nn pos
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold rowError
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e : out H a*(H a b/out H a) = H a b := by
    rcases (r a).eq_or_lt with z | p
    · have h := le_antisymm ((out_bound pos a b).trans z.ge) (pos a b)
      rw [← z,h,zero_mul]
    · exact mul_div_cancel₀ _ p.ne'
  have f : out H a*(J a b*out H b) = productTable J (out H) a b := by unfold productTable; ring
  calc
    _ = (√(out H a)*(√(H a b/out H a)-√(J a b*out H b)))^2 := by
      rw [mul_pow,sq_sqrt (r a)]
    _ = _ := by rw [mul_sub,← sqrt_mul (r a),← sqrt_mul (r a),e,f]

end Response.Regular
