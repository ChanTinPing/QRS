module

public import Response.Regular.HardNormalizer
@[expose] public section

noncomputable section
namespace Response.Regular
variable {B : Type*} [Fintype B]

theorem shifted_restriction (S : Finset B) (m y P v : B → ℝ)
    (np : ∀ b, 0 ≤ P b) (floor : 1/16 ≤ ∑ b, m b)
    (h : ∀ b, v b = m b/(∑ j, m j) - P b) :
    |∑ b ∈ S, v b| ≤ 16*((∑ b ∈ S, |m b-y b|) +
      |∑ b ∈ S, (y b-P b)| + (∑ b ∈ S, P b)*|(∑ b, m b)-1|) := by
  let M := ∑ b, m b
  have n : 0 < M := by change 1/16 ≤ M at floor; linarith
  have e : (∑ b ∈ S, v b)*M =
      (∑ b ∈ S, (m b-y b)) + (∑ b ∈ S, (y b-P b)) - (∑ b ∈ S, P b)*(M-1) := by
    rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by
      rw [h,sub_mul,div_mul_cancel₀ _ n.ne']
      ring
  have u := abs_add_le (∑ b ∈ S, (m b-y b)) (∑ b ∈ S, (y b-P b))
  have j := Finset.abs_sum_le_sum_abs (fun b => m b-y b) S
  have a := abs_sub ((∑ b ∈ S, (m b-y b)) + (∑ b ∈ S, (y b-P b))) ((∑ b ∈ S, P b)*(M-1))
  rw [← e,abs_mul,abs_of_pos n,abs_mul,abs_of_nonneg (Finset.sum_nonneg fun b _ => np b)] at a
  change 1/16 ≤ M at floor
  change _ ≤ 16*(_ + _ + _*|M-1|)
  linarith only [a,u,j,mul_le_mul_of_nonneg_left floor (abs_nonneg (∑ b ∈ S, v b))]

end Response.Regular
