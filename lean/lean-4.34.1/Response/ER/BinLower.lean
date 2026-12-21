module

public import Response.ER.PoissonLower
@[expose] public section
open Real Finset
noncomputable section
namespace Response.ER.Delay

theorem tilt_parameter {d q : ℝ} (hd : 0 < d) (hq : d/2 < q) :
    ∃ z : ℝ, 1 < z ∧ 0 < q*log z - d/2*(z-1) := by
  let z := (d+2*q)/(2*d)
  have h : 1 < z := (one_lt_div (by positivity)).mpr (by linarith)
  have hz : 0 < z := by linarith
  have he : z*(2*d) = d+2*q := div_mul_cancel₀ _ (by positivity)
  have hh : d/2 < q/z := (lt_div_iff₀ hz).mpr (by linarith)
  refine ⟨z,h,sub_pos.mpr ?_⟩
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right hh (sub_pos.mpr h))
  rw [div_mul_eq_mul_div,mul_div_assoc,show (z-1)/z = 1-z⁻¹ by field_simp]
  exact mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hz) (by linarith)

theorem coin_slack {d t : ℝ} (hd : 0 ≤ d) (ht : d < t) {n : ℕ} (hn : 0 < (n:ℝ))
    (hn' : d*t/(t-d) ≤ n) : d/n ≤ 1-exp (-(t/n)) := by
  rw [le_sub_comm,exp_neg]
  have h0 : 0 < t := by linarith
  apply le_trans (b := (t/n+1)⁻¹)
  · exact (inv_le_inv₀ (exp_pos _) (by positivity)).mpr (add_one_le_exp _)
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  have he := (div_le_iff₀ (sub_pos.mpr ht)).mp hn'
  field_simp
  nlinarith

theorem comparison {d q : ℝ} (hd : 0 ≤ d) (hq : d/2 < q) :
    ∃ c N : ℝ, 0 < c ∧ ∀ (n k a : ℕ) [Nontrivial (Fin n)],
      N ≤ n → q*n ≤ (a:ℝ) →
      H (draw (Fin n)) (win (Fin k) 0) a ∅ ≤ colorProb k n d + exp (-(c*n)) := by
  let t := (d+2*q)/2
  have ht : d < t := by unfold t; linarith
  obtain ⟨z,hz,hc⟩ := tilt_parameter (hd.trans_lt ht) (by unfold t; linarith : t/2 < q)
  refine ⟨_,d*t/(t-d),hc,?_⟩
  intro n k a _ hn ha
  have hn' : 0 < (n:ℝ) := by
    exact_mod_cast (Fintype.card_fin n ▸ Fintype.card_pos : 0 < n)
  apply (flow_lower (hd.trans ht.le) hz.le a k n).trans
  apply add_le_add
  · rw [color_coin]
    apply coin_anti _ (le_min zero_le_one (le_max_left _ _))
      (sub_le_self _ (exp_pos _).le) _ (good_anti k n)
    exact le_trans (min_le_right _ _) (by
      rw [max_eq_right (div_nonneg hd hn'.le)]
      exact coin_slack hd ht hn' hn)
  rw [exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right ha (log_pos hz).le]
end Response.ER.Delay
