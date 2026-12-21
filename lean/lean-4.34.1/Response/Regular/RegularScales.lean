module

public import Response.Regular.MomentCoefficient
public import Response.Regular.RegularTailSmall
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

structure RegularScales (k d M N : ℝ) : Prop where
  large : 2 ≤ k
  size : 2 ≤ root100 k
  nn : 0 ≤ N
  low : 0 ≤ slotRate k
  high : slotRate k ≤ 1
  rate : 2*M*exp 1 * exp (-d*((1-1/1000000)/k-((127:ℕ):ℝ)/4*((1/10^9)/k))) ≤ 1/k*slotRate k
  multiplier : 256 * exp 2 * d^2 * (10000*(1+((127:ℕ):ℝ))*N) ≤ root100 k^4
  tail : ∀ (W : ℝ) (s : ℕ), s ≤ 4 →
    256*k^s*(exp 2*(d^2*(153600000*k^3*W^2))*
      (2*exp (k*(√k*(1+2*M*exp 1)^2*exp (-d*((1-1/1000000)/k))))) / (√k)^64) ≤
      (1/k)^2*W^2

theorem uniform_scales (C : ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, |(d:ℝ)-2*k*log k| ≤ C*log k →
      RegularScales k ((d+1:ℕ):ℝ) (slotDiscount k d t)
        (normFactor (Fin k) 127 k (160*softCut k/t)) := by
  filter_upwards [uniform_slot_window C,uniform_discount C ht
    (show (0:ℝ) < 1/100 by norm_num),eventually_ge_atTop (2:ℕ),
    root100_grows.eventually (eventually_ge_atTop 2),
    root100_grows.eventually (eventually_ge_atTop momentConstant),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop tailConstant),
    polylog_rate 3 (show (0:ℝ)<1/100 by norm_num) (show 0 < 1 by decide),
    polylog_rate (320/t) (show (0:ℝ)<1/100 by norm_num) (show 0 < 10 by decide)]
    with k s cap hk hx big tail dg rate
  intro d win
  obtain ⟨l,low,high⟩ := s d win
  have h : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have kp : 0 < (k:ℝ) := by linarith
  have m := discount_pos (d := d) (show 1 ≤ (k:ℝ) by linarith) ht
  obtain ⟨a,b⟩ := regular_decay kp (by linarith) m (cap d win) low
  obtain ⟨z,w⟩ := slotRate_range kp (by linarith)
  have p : 0 ≤ softCut k := div_nonneg (by positivity) (by linarith)
  have u : 0 ≤ 160*softCut k/t := by positivity
  have v : 160*softCut k/t ≤ root100 k/k := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (soft_cut_upper h)
      (by norm_num : (0:ℝ) ≤ 160)) ht.le).trans ?_
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right rate kp.le)
    ring
  have e : ((d+1:ℕ):ℝ) ≤ k*root100 k := by
    rw [pow_one] at dg
    exact high.trans ((show 3*(k:ℝ)*log k = k*(3*log k) by ring).trans_le
      (mul_le_mul_of_nonneg_left dg kp.le))
  have dk := (show root100 k ≤ k from
    (le_self_pow₀ (show 1 ≤ root100 k by linarith) (by decide : 100 ≠ 0)).trans_eq (root100_pow kp))
  have dd : ((d+1:ℕ):ℝ) ≤ (k:ℝ)^2 :=
    e.trans ((mul_le_mul_of_nonneg_left dk kp.le).trans_eq (sq _).symm)
  exact ⟨h,hx,normFactor_pos _ _ kp u,z,w,a,
    moment_coefficient kp (by rw [Fintype.card_fin]) (Nat.cast_nonneg _) e big u v,
    fun W _ hs => regular_tail_small (by linarith) tail (Nat.cast_nonneg _) dd hs b⟩

end Response.Regular
