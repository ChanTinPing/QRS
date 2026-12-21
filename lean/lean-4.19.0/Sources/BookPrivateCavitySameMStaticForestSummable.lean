module

public import BookPrivateCavitySameMStaticForestCutNumerics
public import Mathlib.Analysis.SpecificLimits.Normed
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators Topology
open Filter

theorem polynomial_switch_tail_summable (p : ℕ) :
    Summable (fun L : ℕ=>((L+1:ℕ):ℝ)^p*(117/125:ℝ)^L) := by
  let b : ℝ := 117/125
  have hb : ‖b‖<1 := by norm_num [b,Real.norm_eq_abs]
  have hb' : b≠0 := by norm_num [b]
  have h := (summable_pow_mul_geometric_of_norm_lt_one p hb).comp_injective Nat.succ_injective
  have hh := h.mul_right b⁻¹
  apply hh.congr
  intro L
  change ((L+1:ℕ):ℝ)^p*b^(L+1)*b⁻¹=((L+1:ℕ):ℝ)^p*b^L
  rw [pow_succ,mul_assoc,mul_assoc,mul_inv_cancel₀ hb',mul_one]

theorem marked_forest_profile_summable (i m l : ℕ) :
    Summable (fun L : ℕ=>((L+1:ℕ):ℝ)^m*((i+L:ℕ):ℝ)^(m+l)*(117/125:ℝ)^L) := by
  have h := (polynomial_switch_tail_summable (m+(m+l))).mul_left (((i+1:ℕ):ℝ)^(m+l))
  apply Summable.of_nonneg_of_le (fun _=>by positivity) _ h
  intro L
  have hIL : ((i+L:ℕ):ℝ)≤((i+1:ℕ):ℝ)*((L+1:ℕ):ℝ) := by
    push_cast
    nlinarith [mul_nonneg (show 0≤(i:ℝ) by positivity) (show 0≤(L:ℝ) by positivity)]
  have hh := pow_le_pow_left₀ (by positivity) hIL (m+l)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) (by positivity)).trans_eq ?_
  rw [pow_add,mul_pow]
  ring

end JSP960.BookPrivateCavity.SameM
