module

public import Response.ER.Contract
@[expose] public section

/-! Explicit interval for the small branch. The cutoff here is only for
invariance and fixed-point uniqueness, not the random graph theorem. -/
open MeasureTheory Real
noncomputable section
namespace Response.ER

theorem window_bound {x d : ℝ} (hx : 10000 ≤ x)
    (lo : (2*x-1)*log x-2 ≤ d) (hi : d ≤ (2*x-1)*log x) :
    0 < d ∧ (x-1)*exp (-d*(1-2/(x-1))/x) ≤ 2/(x-1) ∧
    d*(6/x)*(x-1)*exp (-d*(1-2/(x-1))/x) < 1 := by
  have h0 : 0 < x := by linarith
  have hm : 0 < x-1 := by linarith
  have h2 : (1:ℝ)/2 ≤ log 2 := by
    have e := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at e
    linarith
  have hl := h2.trans (log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : 2 ≤ x))
  have ht : 0 < log x := by linarith
  have hu : 50 * log x ≤ x := by
    have hs := log_le_sub_one_of_pos (sqrt_pos.mpr h0)
    rw [log_sqrt h0.le] at hs
    have hs' : 100 ≤ √x := by nlinarith [sq_sqrt h0.le, sqrt_nonneg x]
    nlinarith [sq_sqrt h0.le]
  have hd : 0 < d := by nlinarith
  have hd' : d ≤ 2*x*log x := by linarith
  have hb : d*(2/(x-1)) ≤ 8*log x := by
    rw [← mul_div_assoc,div_le_iff₀ hm]
    nlinarith
  have he : exp (-d*(1-2/(x-1))/x) ≤ 2/x^2 := by
    have u : -d*(1-2/(x-1))/x ≤ log 2 - (log x + log x) := by
      rw [div_le_iff₀ h0]
      nlinarith only [hx,hb,lo,hu,mul_le_mul_of_nonneg_right h2 h0.le]
    refine (exp_le_exp.mpr u).trans (le_of_eq ?_)
    rw [exp_sub,exp_add,exp_log h0,exp_log (by norm_num : (0:ℝ)<2),sq]
  refine ⟨hd,(mul_le_mul_of_nonneg_left he hm.le).trans ?_,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left he (by positivity)) ?_⟩
  · field_simp
    linarith
  · field_simp
    have hv := mul_le_mul_of_nonneg_right hd' hm.le
    nlinarith only [hv, mul_le_mul_of_nonneg_left hu (show 0 ≤ x*(x-1) by positivity),
      mul_pos (sq_pos_of_pos h0) hm,mul_pos h0 h0]

theorem small_branch {k : ℕ} {d : ℝ} (hk : 10000 ≤ k)
    (lo : (2*(k:ℝ)-1)*log k-2 ≤ d) (hi : d ≤ (2*(k:ℝ)-1)*log k) :
    ∃ hd : 0 < d, ∃! P : Law, wild P ≤ 2/((k:ℝ)-1) ∧
      P = transform (by omega : 2 ≤ k) hd.le P := by
  have h : (10000:ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hd,hb,hc⟩ := window_bound h lo hi
  have hm : 0 < (k:ℝ)-1 := by linarith
  exact ⟨hd,unique_small (by omega : 3 ≤ k) hd (by positivity) hb hc⟩
end Response.ER
