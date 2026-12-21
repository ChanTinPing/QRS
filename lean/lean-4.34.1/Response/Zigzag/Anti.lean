module

public import Response.Zigzag.Plant
public import Response.Zigzag.Clip
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag
variable {n b : ℕ}

theorem mean_count (n b : ℕ) : ∑ G : Graph n, (count b G:ℝ) =
    Fintype.card (Graph n) * expected n b := by
  have h := density_ratio b (fun _ : Graph n => (1:ℝ))
  have ht : (2:ℝ)^(b.choose 2) ≠ 0 := by positivity
  simp only [sub_self,sum_const_zero,mul_one,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left ht)

theorem anti (X : Graph n → ℝ) (A : Finset (Graph n)) {d z h : ℝ} (hh : 0 ≤ h)
    (hm : ∀ G (i : Label n b), X G ≤ X (plant G i))
    (hd : ∀ G ∈ A, d ≤ ∑ i : Label n b, min 1 (X (plant G i)-X G)) :
    (hits X A z h).card * d ≤
      (2:ℝ)^(b.choose 2) * (h+1) * ∑ G : Graph n, |(count b G:ℝ) - expected n b| := by
  apply (clipped_drift X plant A hm hd z h).trans
  rw [density_ratio b (fun G => clip z h (X G)),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum]
  apply sum_le_sum
  intro G _
  rw [mul_comm (h+1)]
  exact mul_le_mul (le_abs_self _) (min_le_left _ _)
    (le_min (by linarith) (le_max_right _ _)) (abs_nonneg _)
end Response.Zigzag
