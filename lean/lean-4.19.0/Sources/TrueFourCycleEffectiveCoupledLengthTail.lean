module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators

/-- Removing a coupled total-length restriction must be charged on the
positive tail, not on the signed kernel remaining after summation. -/
theorem effective_coupled_length_tail {K : Type*} [DecidableEq K]
    (s : Finset K) (l r : K → ℕ) (M : ℕ)
    (f w : K → ℝ) (hw : ∀ z ∈ s, |f z|≤w z) :
    |(∑ z ∈ s, f z) - (∑ z ∈ s.filter (fun z=>l z+r z≤M), f z)|
      ≤ (∑ z ∈ s.filter (fun z=>M<l z+r z), w z) := by
  have ht (z : K) : (¬ l z+r z≤M) ↔ M<l z+r z := not_le
  have hs := sum_filter_add_sum_filter_not s (fun z=>l z+r z≤M) f
  have hx : s.filter (fun z => ¬ l z+r z≤M) =
      s.filter (fun z => M<l z+r z) := by
    ext z
    simp only [mem_filter, ht]
  rw [hx] at hs
  rw [←hs, add_sub_cancel_left]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (fun z hz => hw z (mem_filter.mp hz).1))

/-- The total-length truncation may be paid by a positive generating
function evaluated at any fixed radius at least one. -/
theorem effective_coupled_length_genfun {K : Type*} [DecidableEq K]
    (s : Finset K) (l r : K → ℕ) (M : ℕ)
    (f w : K → ℝ) (hw : ∀ z ∈ s, |f z|≤w z)
    {b : ℝ} (hb : 1≤b) :
    |(∑ z ∈ s, f z) - (∑ z ∈ s.filter (fun z=>l z+r z≤M), f z)|
      ≤ (∑ z∈s, b^(l z+r z)*w z) / b^(M+1) := by
  have hb0 : 0<b := zero_lt_one.trans_le hb
  have hbM : 0<b^(M+1) := pow_pos hb0 _
  apply (effective_coupled_length_tail s l r M f w hw).trans
  apply (le_div_iff₀ hbM).2
  rw [Finset.sum_mul]
  refine (sum_le_sum (fun z hz => ?_)).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun z hz _ =>
      mul_nonneg (pow_nonneg hb0.le _) ((abs_nonneg _).trans (hw z hz))))
  have hzₛ := (mem_filter.mp hz).1
  have hm : M+1≤l z+r z := (mem_filter.mp hz).2
  rw [mul_comm (w z)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hm)
    ((abs_nonneg _).trans (hw z hzₛ))

#print axioms effective_coupled_length_genfun
#print axioms effective_coupled_length_tail
end JSP960.TrueFourCycle
