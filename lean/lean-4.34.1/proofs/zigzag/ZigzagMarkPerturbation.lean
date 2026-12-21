module

public import ZigzagMarkBoundedDifferences
public import ZigzagMarkTiltDifference
@[expose] public section

/-! Combining a centered quadratic perturbation with a small
absolute off-diagonal exponential moment. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {Ω : Type*} [Fintype Ω]

theorem markPerturbation_error (μ f g : Ω → ℝ) (nn : ∀ a, 0 ≤ μ a) (total : ∑ a, μ a = 1)
    {m δ σ E : ℝ} (δn : 0 ≤ δ) (σn : 0 ≤ σ)
    (mean : |markMean μ f-m| ≤ δ)
    (centered : markMean μ (fun a => exp (2*(f a-markMean μ f))) ≤ exp (2*σ))
    (offdiag : markMean μ (fun a => exp (2*|g a|)) ≤ 1+E) :
    |markMean μ (fun a => exp (f a+g a-m))-1| ≤ δ+(exp (2*δ+2*σ)-1)+E := by
  let M := markMean μ f
  let w := markMean μ (fun a => exp (f a+g a-m))
  have En : 0 ≤ E := by
    have h : 1 ≤ markMean μ (fun a => exp (2*|g a|)) := by
      unfold markMean
      rw [← total]
      refine sum_le_sum fun a _ => le_mul_of_one_le_right (nn a) (one_le_exp_iff.mpr (by positivity))
    linarith only [h,offdiag]
  have eAbs : markMean μ (fun a => |g a|) ≤ E/2 := by
    have h : 1+2*markMean μ (fun a => |g a|) ≤ markMean μ (fun a => exp (2*|g a|)) := by
      have e := sum_le_sum (s:=(univ : Finset Ω))
        (fun a _ => mul_le_mul_of_nonneg_left (add_one_le_exp (2*|g a|)) (nn a))
      simp_rw [mul_add,mul_one,mul_left_comm (μ _) 2,sum_add_distrib,← mul_sum,total] at e
      unfold markMean
      linarith only [e]
    linarith only [h,offdiag]
  have low : 1-δ-E/2 ≤ w := by
    have h := sum_le_sum (s:=(univ : Finset Ω))
      (fun a _ => mul_le_mul_of_nonneg_left (add_one_le_exp (f a+g a-m)) (nn a))
    simp only [mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,← sum_mul,total,one_mul] at h
    have ge : -markMean μ (fun a => |g a|) ≤ markMean μ g := by
      unfold markMean
      simp only [← sum_neg_distrib,← mul_neg]
      exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (neg_abs_le _) (nn a)
    change M+markMean μ g-m+1 ≤ w at h
    linarith only [h,ge,eAbs,(abs_le.mp mean).1]
  have hprod : markMean μ (fun a => exp (2*(f a-m))) ≤ exp (2*δ+2*σ) := by
    have p (a : Ω) : exp (2*(f a-m)) = exp (2*(M-m))*exp (2*(f a-M)) := by rw [← exp_add]; congr 1; ring
    unfold markMean
    simp_rw [p,mul_left_comm (μ _) (exp _),← mul_sum]
    rw [exp_add]
    exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mp mean).2 (by norm_num)))
      centered (sum_nonneg fun a _ => mul_nonneg (nn a) (exp_pos _).le) (exp_pos _).le
  have high : w ≤ (exp (2*δ+2*σ)+(1+E))/2 := by
    have p (a : Ω) : exp (f a+g a-m) ≤ (exp (2*(f a-m))+exp (2*|g a|))/2 := by
      have e := convexOn_exp.2 (Set.mem_univ (2*(f a-m))) (Set.mem_univ (2*|g a|))
        (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (show (1/2:ℝ)+1/2=1 by norm_num)
      change exp ((1/2:ℝ)*(2*(f a-m))+(1/2:ℝ)*(2*|g a|)) ≤ _ at e
      refine (exp_le_exp.mpr (by linarith only [le_abs_self (g a)])).trans (e.trans_eq (by ring))
    refine (sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (p a) (nn a))).trans ?_
    simp only [← mul_div_assoc,mul_add,← sum_div,sum_add_distrib]
    exact div_le_div_of_nonneg_right (add_le_add hprod offdiag) (by norm_num)
  have δσ : 0 ≤ exp (2*δ+2*σ)-1 := sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))
  exact abs_le.mpr ⟨by linarith only [low,δσ,En],by linarith only [high,δσ,δn,En]⟩

end Response.Zigzag.Replica.FibreRepair
