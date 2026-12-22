module

public import TrueFourCycleFreshShortNativeTipPayment
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section

namespace JSP960.TrueFourCycle
open scoped BigOperators
noncomputable section

/-- Exact mass-step budget; no continuous interpolation or adjustment
of the density parameter is used. -/
theorem off_native_mass_step_inv_le_log {m : ℝ} (hm : 3 < m) :
    3/m ≤ Real.log m-Real.log (m-3) := by
  have hm₀ : 0 < m := by linarith
  have hm₁ : 0 < m-3 := by linarith
  have hh := Real.log_le_sub_one_of_pos (div_pos hm₁ hm₀)
  rw [Real.log_div hm₁.ne' hm₀.ne',
    show (m-3)/m-1 = -(3/m) by
      field_simp [hm₀.ne']
      ring] at hh
  linarith only [hh]

theorem off_native_accepted_log_telescope (m : ℝ) (L : ℕ)
    (hm : 0 < m-3*(L:ℝ)) :
    (∑ i∈Finset.range L, 3/(m-3*(i:ℝ)))≤
      Real.log m-Real.log (m-3*(L:ℝ)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have h' : 3 < m-3*(L:ℝ) := by push_cast at hm; linarith
    have hI := ih (show 0 < m-3*(L:ℝ) by linarith)
    have hJ := off_native_mass_step_inv_le_log h'
    rw [Finset.sum_range_succ,Nat.cast_succ]
    have he : m-3*((L:ℝ)+1)=m-3*(L:ℝ)-3 := by ring
    rw [he]
    linarith only [hI,hJ]

/-- A uniform small power bound on the price suffices; integrating a
pointwise h-dependent envelope exactly is unnecessary on the fixed band. -/
theorem off_native_accepted_log_weighted (m B : ℝ) (L : ℕ)
    (hm : 0 < m-3*(L:ℝ)) (hB : 0≤B) (f : ℕ→ℝ)
    (hf : ∀ i<L, f i≤B) :
    (∑ i∈Finset.range L, 3/(m-3*(i:ℝ))*f i)≤
      B*(Real.log m-Real.log (m-3*(L:ℝ))) := by
  calc
    _ ≤ ∑ i∈Finset.range L, 3/(m-3*(i:ℝ))*B := by
      apply Finset.sum_le_sum
      intro i hi
      have hiL : i<L := Finset.mem_range.mp hi
      have hR : (i:ℝ)≤L := by exact_mod_cast hiL.le
      exact mul_le_mul_of_nonneg_left (hf i hiL) (div_nonneg (by norm_num) (by linarith only [hm,hR]))
    _ = B*(∑ i∈Finset.range L, 3/(m-3*(i:ℝ))) := by rw [Finset.mul_sum]; simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (off_native_accepted_log_telescope m L hm) hB

end
end JSP960.TrueFourCycle
