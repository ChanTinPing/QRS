module

public import Response.Regular.TwoMass
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

variable {C D : Type*} [DecidableEq C] [Fintype D]

theorem small_avoid (π σ : D → C) (p : D → ℝ) (norm : ∑ a, p a = 1)
    (I J : Finset C) {b h d W : ℝ} (hn : 0 ≤ h) (hd : 0 ≤ d)
    (lm : ∀ i ∈ I, b ≤ ∑ a, if π a = i then p a else 0)
    (ln : ∀ i ∈ J, b ≤ ∑ a, if σ a = i then p a else 0)
    (cap : ∀ i ∈ I, ∀ j ∈ J, (∑ a, if π a = i ∧ σ a = j then p a else 0) ≤ h)
    (few : ((I.card+J.card:ℕ):ℝ) ≤ 4*W) :
    exp (-d*(1-avoidPair π σ p I J)) ≤ exp (-d*(b-W*h))^(I.card+J.card) := by
  have m := two_mass_lower π σ p norm I J lm ln cap
  have u : (I.card:ℝ)*J.card ≤ ((I.card+J.card:ℕ):ℝ)*W := by
    rw [Nat.cast_add] at few ⊢
    nlinarith only [sq_nonneg ((I.card:ℝ)-J.card),
      mul_le_mul_of_nonneg_left few (show (0:ℝ) ≤ (I.card:ℝ)+J.card by positivity)]
  rw [← exp_natCast_mul]
  apply exp_le_exp.mpr
  refine (mul_le_mul_of_nonpos_left m (neg_nonpos.mpr hd)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right u hn) hd]

end Response.Regular
