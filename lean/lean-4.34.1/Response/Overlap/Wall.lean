module

public import Response.Overlap.Row
@[expose] public section
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Overlap
variable {I : Type} [Fintype I] {x : I → ℝ} {k d u : ℝ}

theorem Row.wall (h : Row k x) (hk : 2 < k) (hd : 0 ≤ d) :
    G k d x ≤ -ordinary k d - ∑ i, x i*log (x i) -
       (d/2/(k-1))*(1-∑ i, x i^2) := by
  have hp : 0 < k := by linarith
  have hm : 0 < k-1 := by linarith
  have he (i : I) : x i * log (kernel k (x i)) ≤
      x i * (-log ((k-1)/k)) - (x i-x i^2)/(k-1) := by
    have hh : 0 < k-2+x i := by linarith [h.nn i]
    have hv := log_le_sub_one_of_pos (div_pos hh hm)
    have hl : log (kernel k (x i)) =
        -log ((k-1)/k) + log ((k-2+x i)/(k-1)) := by
      rw [← log_inv,← log_mul (by positivity) (by positivity)]
      unfold kernel
      congr 1; field_simp
    rw [hl,mul_add]
    have hi : x i * ((k-2+x i)/(k-1)-1) = -(x i-x i^2)/(k-1) := by
      field_simp; ring
    rw [neg_div] at hi
    linarith [mul_le_mul_of_nonneg_left hv (h.nn i)]
  have hu := sum_le_sum (s := univ) fun i _ => he i
  simp only [div_eq_mul_inv,sum_sub_distrib,← sum_mul,h.total] at hu
  unfold G ordinary bonus
  rw [h.entropy hp]
  have hv := mul_le_mul_of_nonneg_left hu (show 0 ≤ d/2 by positivity)
  simp only [div_eq_mul_inv] at hv ⊢
  linarith

theorem Row.collision (h : Row k x) (j : I) (hu : mass x (univ.erase j) = u) :
    2*u*(1-u) ≤ 1 - ∑ i, x i^2 := by
  unfold mass at hu
  have he : x j + u = 1 := by rw [← hu,add_sum_erase _ _ (mem_univ _),h.total]
  have hl (i) (hi : i ∈ univ.erase j) : x i ≤ u := by
    rw [← hu]; exact single_le_sum (fun a _ => h.nn a) hi
  have hh : ∑ i ∈ univ.erase j, x i^2 ≤ u^2 := by
    conv_rhs => rw [sq,← hu]; lhs; rw [hu]
    rw [mul_sum]
    exact sum_le_sum fun i hi => by rw [sq]; exact mul_le_mul_of_nonneg_right (hl _ hi) (h.nn i)
  rw [← add_sum_erase _ _ (mem_univ j)]
  rw [show x j = 1-u by linarith]
  linarith
end Response.Overlap
