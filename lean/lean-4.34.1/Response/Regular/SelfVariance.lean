module

public import Response.Regular.SelfGrowth
public import Response.Regular.SelfTilt
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Response.Regular.SelfClass

variable {W Ω : Type} [DecidableEq W] {U : Finset W} {t : Finset Ω} {r : Ω → W → W}

theorem first (D : SelfClass U t r) (size : 1 < U.card)
    (f : W → W → ℝ) (nn : ∀ i j, 0 ≤ f i j) :
    (∑ ω ∈ t, score U f (r ω)) = target U f * t.card := by
  have b (z : ℝ) := D.tilt size (F:=fun _ => z) (c:=0)
    (fun _ _ _ _ _ _ => le_add_of_nonneg_right le_rfl) f nn
  apply le_antisymm
  · simpa only [add_zero,mul_one,sum_const,nsmul_eq_mul] using b 1
  · simpa only [add_zero,mul_neg_one,sum_neg_distrib,sum_const,nsmul_eq_mul,
      mul_neg,neg_le_neg_iff,mul_one] using b (-1)

theorem variance (D : SelfClass U t r) (size : 1 < U.card)
    (f : W → W → ℝ) (hf : ∀ i j, f i j ∈ Set.Icc (0:ℝ) 1) :
    (∑ ω ∈ t, (score U f (r ω)-target U f)^2) ≤ 4 * target U f * t.card := by
  have z := D.first size f fun i j => (hf i j).1
  have b := D.tilt size (D.growth f hf) f fun i j => (hf i j).1
  rw [sum_add_distrib,z,sum_const,nsmul_eq_mul] at b
  simp only [← sq] at b
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,
    sum_const,nsmul_eq_mul,z]
  linarith only [b]

theorem tail (D : SelfClass U t r) (size : 1 < U.card)
    (f : W → W → ℝ) (hf : ∀ i j, f i j ∈ Set.Icc (0:ℝ) 1)
    {s : ℝ} (pos : 0 < s) :
    ((t.filter fun ω => target U f+s ≤ score U f (r ω)).card:ℝ) ≤
      (4 * target U f / s^2) * t.card := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  refine le_trans ?_ (D.variance size f hf)
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum fun ω hw => ?_)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _))
  exact pow_le_pow_left₀ pos.le (by linarith only [(mem_filter.mp hw).2]) _

end Response.Regular.SelfClass
