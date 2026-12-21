module

public import Response.Zigzag.Offer
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag
variable {I Ω : Type} [Fintype I] {A T : Finset I}

def paid (c d : ℝ) (A T : Finset I) (w : Finset I → ℝ) :=
  d*w T ≤ (∑ i, offer w A T i)/2 + c*(T.card*w T)

theorem paid.mix {c d : ℝ} {S : Finset Ω} {v : Ω → Finset I → ℝ}
    (h : ∀ x ∈ S, paid c d A T (v x)) :
    paid c d A T (fun T => ∑ x ∈ S, v x T) := by
  unfold paid at *
  have hh := sum_le_sum h
  simp only [sum_add_distrib,← mul_sum,← sum_div] at hh
  rw [sum_comm] at hh
  apply hh.trans
  refine add_le_add (div_le_div_of_nonneg_right (sum_le_sum ?_) (by norm_num)) le_rfl
  intro i _
  by_cases hi : i ∈ A
  · simp [offer,hi]
  simp only [offer,hi,ite_false]
  exact le_min (sum_le_sum fun _ _ => min_le_left _ _) (sum_le_sum fun _ _ => min_le_right _ _)

theorem paid.of_choice {c d r : ℝ} {w : Finset I → ℝ}
    (hw : ∀ T, 0 ≤ w T) (hc : 0 ≤ c) (hr' : r ≤ 1)
    (hp : w T ≠ 0 → d ≤ c*T.card ∨ ∃ S : Finset I, d ≤ S.card*r/2 ∧
      ∀ i ∈ S, i ∉ A ∧ r*w T ≤ w (insert i T)) : paid c d A T w := by
  have hn (i : I) : 0 ≤ offer w A T i := by
    unfold offer; split
    · exact le_rfl
    exact le_min (hw _) (hw _)
  have hh := sum_nonneg (s := univ) (fun i _ => hn i)
  unfold paid
  have ht := hw T
  rw [← mul_assoc c]
  by_cases hz : w T = 0
  · rw [hz,mul_zero,mul_zero,add_zero]
    exact div_nonneg hh (by norm_num)
  rcases hp hz with he|⟨S,hS,hs⟩
  · exact (mul_le_mul_of_nonneg_right he ht).trans (le_add_of_nonneg_left (by positivity))
  apply le_add_of_le_of_nonneg _ (by positivity)
  apply le_trans (mul_le_mul_of_nonneg_right hS ht)
  rw [div_mul_eq_mul_div,mul_assoc,← nsmul_eq_mul,← sum_const]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => hn i))
  apply sum_le_sum
  intro i hi
  rw [offer,ite_eq_right (hs i hi).1]
  exact le_min (mul_le_of_le_one_left ht hr') (hs i hi).2
end Response.Zigzag
