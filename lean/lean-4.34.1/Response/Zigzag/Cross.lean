module

public import Response.Zigzag.Covar
public import Response.Zigzag.Geom
@[expose] public section
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag
variable {n b : ℕ}

def bill (n b : ℕ) : ℝ :=
  (b+1:ℝ) * ((2:ℝ)^(b.choose 2) + (n.choose b:ℝ) * ratio n b ^ 2)

theorem row_sum (s : Label n b) (hn : b ≤ n) (hr : ratio n b ≤ 1)
    (hc : b * (n:ℝ) ≤ (2:ℝ)^(3*(b:ℝ)/4-1/2)) :
    ∑ t, overlap s t ≤ bill n b := by
  let B := (2:ℝ)^(b.choose 2) + (n.choose b:ℝ) * ratio n b ^ 2
  have he (j : ℕ) (hj : j ∈ range (b+1)) : ∑ t ∈ slice s j, overlap s t ≤ B := by
    have h1 : ∑ t ∈ slice s j, overlap s t =
        (slice s j).card * ((2:ℝ)^(j.choose 2) - 1) := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun t ht => by rw [overlap,(mem_filter.mp ht).2]
    rw [h1]
    by_cases h2 : j < 2
    · rw [Nat.choose_eq_zero_of_lt h2,pow_zero,sub_self,mul_zero]
      unfold B; positivity
    apply le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity))
    rcases le_total b (2*j) with hg|hg
    · exact (near_bound s (Nat.le_of_lt_succ (mem_range.mp hj)) hg hc).trans
        (le_add_of_nonneg_right (by positivity))
    exact (far_bound s (le_of_not_gt h2) hg hn hr).trans (le_add_of_nonneg_left (by positivity))
  have hh := sum_le_sum he
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hh
  apply le_trans _ hh
  simp only [slice,sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro t _
  have hu : (s.val ∩ t.val).card < b+1 := Nat.lt_succ_of_le
    ((card_le_card inter_subset_left).trans_eq (mem_powersetCard.mp s.property).2)
  simp [hu]

theorem cross (hn : b ≤ n) (hr : ratio n b ≤ 1)
    (hc : b * (n:ℝ) ≤ (2:ℝ)^(3*(b:ℝ)/4-1/2)) :
    ∑ s : Label n b, ∑ t, overlap s t ≤ (n.choose b:ℝ) * bill n b := by
  apply le_trans (sum_le_sum (s := univ) fun s _ => row_sum s hn hr hc)
  rw [sum_const,card_univ,size,nsmul_eq_mul]
end Response.Zigzag
