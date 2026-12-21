module

public import ZigzagMarkSubgaussian
public import ZigzagActualLocalMarks
@[expose] public section

/-! Exact change of measure for the independent local marks, with
uniform bounds on the one-site tilted means. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {Ω V : Type*} [Fintype Ω] [Fintype V]

def markTiltNormaliser (μ f : Ω → ℝ) : ℝ := markMean μ (fun a => exp (f a))

def markTilt (μ f : Ω → ℝ) (a : Ω) : ℝ := μ a*exp (f a)/markTiltNormaliser μ f

theorem markTiltNormaliser_pos (μ f : Ω → ℝ) (nn : ∀ a, 0 ≤ μ a) (total : ∑ a, μ a = 1) :
    0 < markTiltNormaliser μ f := by
  have w : ∃ a, 0 < μ a := by
    by_contra! h
    have s := sum_nonpos (s:=(univ : Finset Ω)) (fun a _ => h a)
    rw [total] at s
    norm_num at s
  obtain ⟨a,ha⟩ := w
  exact (mul_pos ha (exp_pos _)).trans_le
    (single_le_sum (f:=fun a => μ a*exp (f a)) (fun b _ => mul_nonneg (nn b) (exp_pos _).le) (mem_univ _))

theorem markTilt_nonneg (μ f : Ω → ℝ) (nn : ∀ a, 0 ≤ μ a) (total : ∑ a, μ a = 1) (a : Ω) :
    0 ≤ markTilt μ f a := div_nonneg (mul_nonneg (nn a) (exp_pos _).le) (markTiltNormaliser_pos μ f nn total).le

theorem markTilt_total (μ f : Ω → ℝ) (nn : ∀ a, 0 ≤ μ a) (total : ∑ a, μ a = 1) :
    (∑ a, markTilt μ f a) = 1 := by
  unfold markTilt
  rw [← sum_div]
  exact div_self (markTiltNormaliser_pos μ f nn total).ne'

theorem markTilt_reweight (μ f : V → Ω → ℝ) (nn : ∀ v a, 0 ≤ μ v a) (total : ∀ v, ∑ a, μ v a = 1)
    (w : (V → Ω) → ℝ) :
    markMean (markProductMass μ) (fun bits => exp (∑ v, f v (bits v))*w bits) =
      (∏ v, markTiltNormaliser (μ v) (f v)) *
        markMean (markProductMass (fun v => markTilt (μ v) (f v))) w := by
  unfold markMean markProductMass markTilt
  rw [mul_sum]
  refine sum_congr rfl fun bits _ => ?_
  dsimp only
  rw [exp_sum,prod_div_distrib,prod_mul_distrib]
  have pos : 0 < ∏ v, markTiltNormaliser (μ v) (f v) :=
    prod_pos fun v _ => markTiltNormaliser_pos (μ v) (f v) (nn v) (total v)
  field_simp [pos.ne']

set_option maxHeartbeats 600000 in
theorem markTilt_mean_change (μ f g : Ω → ℝ) (nn : ∀ a, 0 ≤ μ a) (total : ∑ a, μ a = 1)
    {B M : ℝ} (bound : ∀ a, |f a| ≤ B) (gb : ∀ a, |g a| ≤ M) :
    |markMean (markTilt μ f) g-markMean μ g| ≤ M*(exp (2*B)-1) := by
  let N := markTiltNormaliser μ f
  have np : 0 < N := markTiltNormaliser_pos μ f nn total
  have lo : exp (-B) ≤ N := by
    calc
      _ = ∑ a, μ a*exp (-B) := by rw [← sum_mul,total,one_mul]
      _ ≤ _ := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (exp_le_exp.mpr (abs_le.mp (bound a)).1) (nn a)
  have hi : N ≤ exp B := by
    calc
      _ ≤ ∑ a, μ a*exp B := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (exp_le_exp.mpr (abs_le.mp (bound a)).2) (nn a)
      _ = _ := by rw [← sum_mul,total,one_mul]
  have bo (a : Ω) : |exp (f a)/N-1| ≤ exp (2*B)-1 := by
    have lower : exp (-(2*B)) ≤ exp (f a)/N := by
      refine ((le_of_eq ?_).trans (div_le_div_of_nonneg_left (exp_pos _).le np hi)).trans
        (div_le_div_of_nonneg_right (exp_le_exp.mpr (abs_le.mp (bound a)).1) np.le)
      rw [← exp_sub]
      congr 1
      ring
    have upper : exp (f a)/N ≤ exp (2*B) := by
      refine (div_le_div_of_nonneg_right (exp_le_exp.mpr (abs_le.mp (bound a)).2) np.le).trans
        ((div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) lo).trans_eq ?_)
      rw [← exp_sub]
      congr 1
      ring
    exact abs_le.mpr ⟨by linarith only [lower,add_one_le_exp (2*B),add_one_le_exp (-(2*B))],by linarith only [upper]⟩
  unfold markMean
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun a => μ a*M*(exp (2*B)-1)) (fun a _ => ?_)).trans_eq ?_)
  · unfold markTilt
    change |μ a*exp (f a)/N*g a-μ a*g a| ≤ _
    rw [show μ a*exp (f a)/N*g a-μ a*g a = μ a*g a*(exp (f a)/N-1) by ring,
      abs_mul,abs_mul,abs_of_nonneg (nn a)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (gb a) (nn a)) (bo a) (abs_nonneg _) (mul_nonneg (nn a)
      ((abs_nonneg _).trans (gb a)))
  · rw [← sum_mul,← sum_mul,total,one_mul]

end Response.Zigzag.Replica.FibreRepair
