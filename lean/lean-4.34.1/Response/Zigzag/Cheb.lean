module

public import Response.Zigzag.Median
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag
variable {n : ℕ}

def selected (n : ℕ) (q : ℝ → Prop) := univ.filter fun G : Graph n => q (chi G)

theorem tail {c : ℝ} (h : ∑ G : Graph n, ((chi G:ℝ)-c)^2 ≤
    n * (Fintype.card (Graph n):ℝ)) {r : ℝ} (hr : 0 < r) :
    1 - n/r^2 ≤ prob n (fun x => |x-c| ≤ r) := by
  let p (x : ℝ) := |x-c| ≤ r
  let B := selected n (fun x => ¬p x)
  have hb : B.card * r^2 ≤ (n:ℝ) * (Fintype.card (Graph n):ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ h
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ B)
      (f := fun G => ((chi G:ℝ)-c)^2) (fun _ _ _ => sq_nonneg _))
    apply sum_le_sum
    intro G hG
    simp only [B,selected,mem_filter,mem_univ,true_and] at hG
    have hh : r < |(chi G:ℝ)-c| := lt_of_not_ge hG
    simpa using pow_le_pow_left₀ hr.le hh.le 2
  have he : prob n (fun x => ¬p x) ≤ n/r^2 := by
    change (B.card:ℝ) / Fintype.card (Graph n) ≤ _
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr hb
  change _ ≤ prob n p
  linarith [complement n p]
end Response.Zigzag
