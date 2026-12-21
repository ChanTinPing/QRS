module

public import Response.Regular.LowSurvival
@[expose] public section

open Real Finset Filter Topology Equiv
noncomputable section
namespace Response.Regular.Low

theorem ratio {c r ε : ℝ} (hc : 0 < c) (hr : 0 ≤ r) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ {x y : ℝ},
      c * exp (N*(r-ε)) ≤ x →
      y ≤ exp (N*(2*r+ε)) + x * exp (ε*N) + 1 →
      y ≤ exp (N*(6*ε)) * x^2 := by
  have t := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const he
  filter_upwards [t.eventually (eventually_ge_atTop (-log c)),
    t.eventually (eventually_ge_atTop (log 3))] with N a b
  intro x y first second
  have f : exp (N*(r-2*ε)) ≤ x := by
    refine le_trans ?_ first
    rw [← exp_log hc,← exp_add]
    apply exp_le_exp.mpr
    linarith only [a]
  have px := (exp_pos _).trans_le f
  let B := exp (N*(5*ε)) * x^2
  have e : exp (N*(2*r+ε)) ≤ B := by
    unfold B
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le f 2) (exp_pos _).le)
    rw [sq,← exp_add,← exp_add]
    exact exp_le_exp.mpr (by linarith)
  have g : x * exp (ε*N) ≤ B := by
    unfold B
    rw [sq, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ px.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left f (exp_pos _).le)
    rw [← exp_add]
    exact exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) N])
  have u : 1 ≤ B := (one_le_exp (by positivity : 0 ≤ (N:ℝ)*(2*r+ε))).trans e
  have big : 3 ≤ exp (N*ε) := by
    rw [← exp_log (by norm_num : (0:ℝ)<3)]
    exact exp_le_exp.mpr b
  have z : y ≤ 3 * B := by linarith only [second,e,g,u]
  refine z.trans ((mul_le_mul_of_nonneg_right big (by linarith only [u])).trans_eq ?_)
  unfold B
  rw [← mul_assoc,← exp_add]
  ring_nf

end Response.Regular.Low
