module

public import Response.Regular.DoubleJump
public import Response.Regular.PriceLimit
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

theorem switch_coefficients {k d β w u : ℝ}
    (hk : 2 ≤ k) (hd : 0 ≤ d) (hl : d ≤ 4*k*log k)
    (b : 0 ≤ β) (h : β ≤ 2/(k*(k-1)))
    (m : 0 ≤ w) (cap : w ≤ 4/k^2)
    (floor : 1/(32*k^2) ≤ u) :
    0 ≤ d*(β*w)/u ∧ d*(β*w)/u ≤ 2048*log k/k ∧
    0 ≤ d*(β^2*w)/u ∧ d*(β^2*w)/u ≤ 8192*log k/k^3 := by
  have p : 0 < k := by linarith
  have g : 0 < u := lt_of_lt_of_le (by positivity) floor
  have a : β ≤ 4/k^2 := by
    refine h.trans ?_
    rw [div_le_div_iff₀ (mul_pos p (by linarith)) (by positivity)]
    nlinarith
  have l := hd.trans hl
  refine ⟨by positivity,?_,by positivity,?_⟩
  · refine (div_le_div₀ (by positivity) (mul_le_mul hl (mul_le_mul a cap m (b.trans a))
      (mul_nonneg b m) l) (by positivity) floor).trans_eq ?_
    field_simp
    ring
  · refine (div_le_div₀ (by positivity) (mul_le_mul hl (mul_le_mul (pow_le_pow_left₀ b a 2) cap m
      (sq_nonneg _)) (by positivity) l) (by positivity) floor).trans_eq ?_
    field_simp
    ring

def lineEps (k : ℝ) := 128/log k^5

theorem line_epsilon {k : ℕ} (hk : 2 ≤ (k:ℝ)) (l : 4 ≤ log k) :
    0 ≤ lineEps k ∧ lineEps k ≤ 1 ∧ 4/(k:ℝ) ≤ lineEps k * softCut k := by
  have p : 0 < (k:ℝ) := by linarith
  have u : 0 < (k:ℝ)-1 := by linarith
  have w : 0 < log k := by linarith
  have g : log k - log 2 ≤ log ((k:ℝ)-1) := by
    rw [← log_div p.ne' (by norm_num)]
    exact log_le_log (by positivity) (by linarith)
  have r : log k/2 ≤ log ((k:ℝ)-1) := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have v : 1 ≤ log ((k:ℝ)-1) := by linarith
  have b := (pow_le_pow_left₀ (by linarith : 0 ≤ log k/2) r 5).trans
    (pow_le_pow_right₀ v (by decide : 5 ≤ 10))
  unfold lineEps softCut
  refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_,?_⟩
  · exact le_trans (by norm_num : (128:ℝ) ≤ 4^5) (pow_le_pow_left₀ (by norm_num) l 5)
  · rw [div_mul_div_comm,div_le_div_iff₀ p (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right b p.le,show 0 ≤ log k^5 by positivity]

end Response.Regular
