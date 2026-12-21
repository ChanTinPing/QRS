module

public import Response.Overlap.WindowCost
@[expose] public section
open Real
noncomputable section
namespace Response.Overlap
variable {k d δ : ℝ}

theorem Window.excess (h : Window k d) : d/2 ≤ k*log k := by
  have hp : 0 < k := by linarith [h.size]
  have hm : 0 < k-1 := by linarith [h.size]
  have he : log ((k-1)/k) ≤ -1/k := by
    apply (log_le_sub_one_of_pos (div_pos hm hp)).trans_eq
    field_simp
    ring
  have hx := h.first
  unfold ordinary at hx
  have hd := h.nn
  have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ d/2 by positivity)
  rw [← mul_div_assoc] at hh
  have hi : d/2/k ≤ log k := by
    rw [mul_neg_one,neg_div] at hh
    linarith [show 0 ≤ 0.495/(k-1) by positivity]
  rw [div_le_iff₀ hp,mul_comm] at hi
  exact hi

theorem Window.price_small (h : Window k d) (hδ : 0 < δ) (hu : δ ≤ 0.001)
    (hb : 512 ≤ δ^2*log k) :
    Overlap.price k d ≤ (1-δ/4)*((1+δ/2)*log k) := by
  have hp : 0 < k := by linarith [h.size]
  have hm : 0 < k-1 := by linarith [h.size]
  have hl : 0 ≤ log k := log_nonneg (by linarith)
  have he : δ^2*log k ≤ δ*(k-1) :=
    mul_le_mul (by nlinarith) (log_le_sub_one_of_pos hp) hl hδ.le
  have hi : k/(k-1) ≤ 1+δ/32 := (div_le_iff₀ hm).mpr (by linarith)
  have hh : (k/(k-1))^2 ≤ (1-δ/4)*(1+δ/2) := by
    apply (pow_le_pow_left₀ (by positivity) hi 2).trans
    nlinarith
  apply (mul_le_mul_of_nonneg_right h.excess (show 0 ≤ k/(k-1)^2 by positivity)).trans
  rw [show k*log k*(k/(k-1)^2) = (k/(k-1))^2*log k by field_simp,
    ← mul_assoc (1-δ/4)]
  exact mul_le_mul_of_nonneg_right hh hl
end Response.Overlap
