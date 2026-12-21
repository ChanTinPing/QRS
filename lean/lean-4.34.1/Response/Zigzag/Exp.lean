module

public import Response.Zigzag.Opt
@[expose] public section
open Finset Real
noncomputable section
namespace Response.Zigzag.Tilt
variable {b : ℕ} {y : ℝ}
theorem bound_exp (hb : 50 ≤ b) (hg : 2 ≤ gap b y) :
    exp y ≤ 4 * b * 2^b := by
  have h : 2 ≤ b := by omega
  by_contra! hn
  have hu : 4 * (gap b y - 1) ≤ gap b y := by
    let f (i : ℕ) := ((b:ℝ)-i)*p b y i
    have he : gap b y - 1 = ∑ i ∈ Ico 1 (b-1), ((b:ℝ)-i-1)*p b y i := by
      have e : ∑ i ∈ Ico 1 b, ((b:ℝ)-i-1)*p b y i = gap b y - 1 := by
        simp only [sub_mul,one_mul,sum_sub_distrib,total h,gap]
      rw [← e]
      conv_lhs =>
        arg 1
        rw [← Nat.sub_add_cancel (by omega : 1 ≤ b)]
      rw [sum_Ico_succ_top (by omega : 1 ≤ b-1),Nat.cast_sub (by omega : 1 ≤ b)]
      simp
    have hs : ∑ i ∈ Ico 1 (b-1), f (i+1) ≤ gap b y := by
      rw [sum_Ico_add' f 1 (b-1) 1,Nat.sub_add_cancel (by omega : 1 ≤ b)]
      refine sum_le_sum_of_subset_of_nonneg (by intro i hi; simp at hi ⊢; omega) ?_
      intro i hi _
      have : (i:ℝ) ≤ b := by exact_mod_cast (mem_Ico.mp hi).2.le
      exact mul_nonneg (by linarith) (p_pos h _ _).le
    rw [he,mul_sum]
    refine (sum_le_sum ?_).trans hs
    intro i hi
    have hv : (i:ℝ)+1 ≤ b := by exact_mod_cast (show i+1 ≤ b by simp at hi; omega)
    have hx : 4 * p b y i ≤ p b y (i+1) := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < ((i:ℝ)+1)*2^i)
      rw [ratio]
      have hy := mul_le_mul hv (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (by simp at hi; omega : i ≤ b)) (by positivity) (by positivity)
      linarith [mul_le_mul_of_nonneg_left (show 4 * (((i:ℝ)+1)*2^i) ≤ exp y by
        linarith) (p_pos h y i).le]
    unfold f
    push_cast
    linarith [mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ (b:ℝ)-i-1)]
  linarith
end Response.Zigzag.Tilt
