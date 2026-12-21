module

public import Response.Regular.PolylogRate
public import Response.Regular.DiscountedStar
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

theorem soft_cut_upper {k : ℕ} (hk : 2 ≤ (k:ℝ)) :
    softCut k ≤ 2*log k^10/k := by
  have n : 0 ≤ log ((k:ℝ)-1) := log_nonneg (by linarith)
  have m := log_le_log (show 0 < (k:ℝ)-1 by linarith) (sub_le_self _ (by norm_num : (0:ℝ) ≤ 1))
  have e := pow_le_pow_left₀ n m 10
  rw [softCut,div_le_div_iff₀ (by linarith) (by linarith)]
  linarith only [mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α:=ℝ) k),
    mul_le_mul_of_nonneg_left hk (show 0 ≤ log k^10 by positivity)]

theorem slot_discount_upper {k d : ℕ} {t : ℝ} (ht : 0 < t)
    (hk : 2 ≤ (k:ℝ)) (hl : 1 ≤ log k) (hd : ((d+1:ℕ):ℝ) ≤ 3*k*log k) :
    slotDiscount k d t ≤ (49+15360/t)*log k^11 := by
  have kp : 0 < (k:ℝ) := by linarith
  have l : 0 ≤ log k := by linarith
  have b := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (soft_cut_upper hk) (show (0:ℝ) ≤ 160 by norm_num)) ht.le
  calc
    _ ≤ 1 + 3*k*log k*(4*(4/(k:ℝ) + 4*(160*(2*log k^10/k)/t))) := by
      unfold slotDiscount
      have nn : 0 ≤ softCut k := div_nonneg (by positivity) (by linarith)
      exact add_le_add le_rfl (mul_le_mul hd (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left b (by norm_num))) (by norm_num))
          (by positivity) (by positivity))
    _ = 1 + 48*log k + 15360/t*log k^11 := by field_simp; ring
    _ ≤ _ := by
      linarith only [one_le_pow₀ hl (n:=11),le_self_pow₀ hl (by decide : 11 ≠ 0)]

theorem uniform_discount (C : ℝ) {t a : ℝ} (ht : 0 < t) (ha : 0 < a) :
    ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, |(d:ℝ)-2*k*log k| ≤ C*log k →
      1 + 2*slotDiscount k d t*exp 1 ≤ exp (log k*a) := by
  filter_upwards [uniform_slot_window C,eventually_ge_atTop (2:ℕ),
    polylog_rate (1+2*(49+15360/t)*exp 1) ha (show 0 < 11 by decide)] with k s hk u
  intro d win
  obtain ⟨l,_,h⟩ := s d win
  have g := slot_discount_upper ht (by exact_mod_cast hk : 2 ≤ (k:ℝ)) l h
  refine le_trans ?_ u
  linarith only [one_le_pow₀ l (n:=11),mul_le_mul_of_nonneg_right g (exp_pos 1).le]

end Response.Regular
