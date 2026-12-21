module

public import Response.Overlap.Charge
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Response.Overlap
variable {I : Type} [Fintype I] {x : I → ℝ} {r k : ℝ}

theorem flat (hx : ∀ i, x i ≤ 0.001) (hk : 0 < k)
    (h : r ≤ -0.44 * k * ∑ i, max (1/k-x i) 0 ^ 2) : Flat k x r := by
  have h0 : r ≤ 0 := h.trans (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hk.le) (sum_nonneg fun _ _ => sq_nonneg _))
  refine ⟨hx,h0,?_⟩
  intro C
  have h1 : ∑ i ∈ C, (1 - 2*k*x i) ≤ k^2 * ∑ i, max (1/k-x i) 0 ^ 2 := by
    rw [mul_sum]
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
      (subset_univ C) (fun _ _ _ => by positivity))
    intro i _
    rcases le_total (x i) (1/k) with a|a
    · rw [max_eq_left (sub_nonneg.mpr a),← mul_pow,mul_sub,mul_one_div_cancel hk.ne']
      nlinarith [sq_nonneg (k*x i)]
    rw [max_eq_right (sub_nonpos.mpr a)]
    have := (div_le_iff₀ hk).mp a
    nlinarith
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum] at h1
  unfold mass
  linarith [mul_le_mul_of_nonneg_left h hk.le]

theorem intermediate (r : I → ℝ) (hk : 0 < k) (he : k = Fintype.card I)
    (h : ∀ i, r i ≤ 0.6 / k) (hl : ∃ i, r i ≤ -1) : ∑ i, r i ≤ -(0.4:ℝ) := by
  obtain ⟨i,hi⟩ := hl
  have h1 := single_le_sum (s := univ) (f := fun j => 0.6/k-r j)
    (fun j _ => sub_nonneg.mpr (h j)) (mem_univ i)
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← he,mul_div_cancel₀ _ hk.ne'] at h1
  linarith [show 0 ≤ 0.6/k by positivity]
end Response.Overlap
