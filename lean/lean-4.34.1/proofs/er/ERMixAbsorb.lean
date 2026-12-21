module

public import ERMixLowScale
@[expose] public section

/-! Absorption of the explicit low-block and mixing errors.
For small positive blocks the only extra cutoff is a fixed number
of colours. Below that cutoff the logarithm pays order log k. -/
noncomputable section
namespace Response.ERLower.Mixed
open Real
variable {k : ℕ} {d : ℝ} (w : Scale k d) (hugeL : (10:ℝ)^80 ≤ log k)
  (b h i : ℝ) (nb : 0 ≤ b) (nh : 0 ≤ h) (ni : 0 ≤ i) (total : b+h+i = 1)

def mixErr (k : ℕ) (b h : ℝ) := 4 * (10^14 * h * (1/k + √(b/k)))

namespace Absorb

include w

theorem slow : log k / k ≤ 0.0001 := by
  rw [div_le_iff₀ w.kp]
  nlinarith only [w.strong,w.hL]

theorem tail : exp (-0.9*log k) ≤ 0.1 := by
  rw [neg_mul,exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
  linarith only [add_one_le_exp (0.9*log k),w.hL]

include hugeL

theorem inv_bound : 1/(k:ℝ) ≤ 1/10^40 := by
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [w.exp_log,add_one_le_exp (log k)])

theorem small_log (le : b ≤ 10^40/(k:ℝ)) (hn : 0 ≤ b) :
    log (b + exp (-0.9*log k)) ≤ -0.8*log k := by
  have he : (10:ℝ)^40 ≤ exp (0.1*log k) := by linarith [add_one_le_exp (0.1*log k)]
  have t : b ≤ exp (-0.9*log k) := by
    refine le.trans ((div_le_iff₀ w.kp).mpr ?_)
    conv_rhs => rhs; rw [← w.exp_log]
    rw [← exp_add,show -0.9*log k+log k=0.1*log k by ring]
    exact he
  rw [log_le_iff_le_exp (by positivity)]
  have p := mul_le_mul_of_nonneg_left (by linarith : 2 ≤ exp (0.1*log k))
    (exp_pos (-0.9*log k)).le
  rw [← exp_add,show -0.9*log k+0.1*log k= -0.8*log k by ring] at p
  linarith

omit hugeL in
theorem base_charge (hu : h ≤ 1) :
    100*(log k/(k:ℝ)^2)*h ≤ 0.01 * (1/k) := by
  have kp := w.kp
  have lp := w.Lpos
  refine (mul_le_of_le_one_right (by positivity) hu).trans ?_
  have a := mul_le_mul_of_nonneg_right (slow w) (div_nonneg zero_le_one kp.le)
  simp only [div_eq_mul_inv,← inv_pow] at a ⊢
  linarith only [a]

end Absorb

include w hugeL nb nh ni total

theorem absorb_large (hb : 1/2 ≤ b) (hm : 1/(k:ℝ) ≤ h+i) :
    b*log b + 0.01*(1-b+1/k) + mixErr k b h + 10*(log k/k)*(h+i+1/k) ≤ 0 := by
  have kp := w.kp
  have hu : b ≤ 1 := by linarith
  have n : 0 ≤ 1/(k:ℝ) := by positivity
  have r : √(b/k) ≤ 1/(10:ℝ)^20 := by
    rw [sqrt_le_iff]
    exact ⟨by positivity,(div_le_div_of_nonneg_right hu kp.le).trans
      ((Absorb.inv_bound w hugeL).trans_eq (by norm_num))⟩
  have m : mixErr k b h ≤ 0.01*h := by
    have p := mul_le_mul_of_nonneg_left (add_le_add (Absorb.inv_bound w hugeL) r) nh
    unfold mixErr
    linarith only [p,nh]
  have l := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by linarith : 0 < b)) nb
  have a := mul_le_mul_of_nonneg_right (Absorb.slow w)
    (show 0 ≤ h+i+1/k by linarith)
  linarith only [m,l,a,hm,ni,nh,n,total,mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hu)]

theorem absorb_small (hb : b < 1/2) (hm : 1/(k:ℝ) ≤ b+i) (bp : b = 0 ∨ 1/(k:ℝ) ≤ b) :
    b*log (b+exp (-0.9*log k)) + mixErr k b h + 2*(log k/k)*b + 100*(log k/(k:ℝ)^2)*h ≤
      0.000000000000001*log k*i := by
  have kp := w.kp
  have lp := w.Lpos
  have hu : h ∈ Set.Icc (0:ℝ) 1 := ⟨nh,by linarith⟩
  have e := Absorb.base_charge w h hu.2
  have n : 0 ≤ 1/(k:ℝ) := by positivity
  have a := mul_le_mul_of_nonneg_right (Absorb.slow w) nb
  have m : mixErr k b h ≤ 4 * 10^14 * (1/k + √(b/k)) := by
    unfold mixErr
    have p := mul_le_mul_of_nonneg_right hu.2 (show 0 ≤ 1/(k:ℝ) + √(b/k) by positivity)
    linarith only [p]
  rcases bp with hz|be
  · subst b
    simp only [zero_mul,zero_div,sqrt_zero,add_zero,zero_add,mul_zero] at hm m ⊢
    linarith only [e,m,mul_le_mul_of_nonneg_right hugeL ni,hm,n]
  by_cases lt : b ≤ 10^40/(k:ℝ)
  · have r : √(b/k) ≤ b := by
      rw [sqrt_le_iff]
      exact ⟨nb,by rw [div_eq_mul_one_div,pow_two]; exact mul_le_mul_of_nonneg_left be nb⟩
    have l := mul_le_mul_of_nonneg_left (Absorb.small_log w hugeL b lt nb) nb
    have q := mul_le_mul_of_nonneg_right hugeL nb
    linarith only [l,m,a,e,q,r,be,nb,mul_nonneg lp.le ni]
  have r : √(b/k) ≤ b/10^20 := by
    have f : 1/(k:ℝ) ≤ b/10^40 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ)<10^40)]
      exact le_trans (le_of_eq (by ring : 1/(k:ℝ) * 10^40 = 10^40/k)) (le_of_not_ge lt)
    rw [sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [div_eq_mul_one_div]
    exact (mul_le_mul_of_nonneg_left f nb).trans_eq (by ring)
  have l := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (show 0 < b+exp (-0.9*log k) by positivity)) nb
  have c := mul_le_mul_of_nonneg_left
    (show b+exp (-0.9*log k) ≤ 0.6 by linarith [Absorb.tail w]) nb
  have ib := le_of_not_ge lt
  rw [div_eq_mul_one_div] at ib
  linarith only [m,r,ib,l,c,a,e,nb,mul_nonneg lp.le ni]

#print axioms absorb_small
#print axioms absorb_large
end Response.ERLower.Mixed
