module

public import Response.Regular.SoftActivity
public import Response.Regular.DiscountRate
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

def softZ (k : ℝ) := exp (log k*(1-1/10^13))
def softY (k : ℝ) := exp (log k*(1/8))
def softH (k : ℝ) := (1/10^18)/k

variable {k A d : ℝ}

theorem soft_decay (hk : 0 < k) (hl : 0 ≤ log k) (ha : 0 ≤ A)
    (u : 1 + A ≤ exp (log k*(1/10^15)))
    (hd : (2-1/10^15)*k*log k ≤ d) :
    SoftRates k A d (softH k) (softZ k) (softY k) := by
  have hz : 1 ≤ softZ k := one_le_exp_iff.mpr (mul_nonneg hl (by norm_num))
  have hy : 1 ≤ softY k := one_le_exp_iff.mpr (mul_nonneg hl (by norm_num))
  have w : 1+softY k*A ≤ softY k^2 := by
    have e : 1+A ≤ softY k := u.trans (exp_le_exp.mpr (by linarith only [hl]))
    linarith only [hy,mul_le_mul_of_nonneg_left e (show 0 ≤ softY k by linarith only [hy])]
  have bound (c : ℝ) (hc : 0 ≤ c) :
      -d*(c/k) ≤ -((2-1/10^15)*log k*c) := by
    have n := mul_le_mul_of_nonneg_right hd (div_nonneg hc hk.le)
    rw [show (2-1/10^15)*k*log k*(c/k) = (2-1/10^15)*log k*c by field_simp] at n
    linarith only [n]
  have b (c : ℝ) (hc : 32*(1/10^18) ≤ c) :
      softZ k*A * exp (-d*(c/k-32*softH k)) ≤
        exp (log k*(1-1/10^13)+log k*(1/10^15)-
          (2-1/10^15)*log k*(c-32*(1/10^18))) := by
    have e := show A ≤ exp (log k*(1/10^15)) by linarith only [u]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e
      (show 0 ≤ softZ k by linarith only [hz])) (exp_pos _).le).trans ?_
    unfold softZ softH
    rw [← exp_add,← exp_add,← mul_div_assoc 32 _ k,← sub_div]
    apply exp_le_exp.mpr
    linarith only [bound _ (sub_nonneg.mpr hc)]
  refine ⟨hz,hy,?_,?_,?_,?_,w⟩
  · unfold softZ softY
    rw [← exp_natCast_mul,← exp_natCast_mul]
    apply exp_le_exp.mpr
    push_cast
    linarith only [hl]
  · refine (b _ (by norm_num : (32:ℝ)*(1/10^18) ≤ 1/2-1/10^15)).trans ?_
    exact exp_le_one_iff.mpr (by linarith only [hl])
  · refine (b _ (by norm_num : (32:ℝ)*(1/10^18) ≤ 1-1/10^15)).trans ?_
    rw [show 1/k = exp (-log k) by rw [exp_neg,exp_log hk,one_div]]
    exact exp_le_exp.mpr (by linarith only [hl])
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) w 2) (exp_pos _).le) hk.le).trans ?_
    unfold softY
    rw [← exp_natCast_mul,← exp_natCast_mul,← exp_add]
    conv_lhs => lhs; rw [← exp_log hk]
    rw [← exp_add]
    apply exp_le_one_iff.mpr
    push_cast
    linarith only [hl,bound (9/10) (by norm_num)]

end Response.Regular
