module

public import Response.Regular.GradientCrude
public import Response.Regular.BareLaw
@[expose] public section

noncomputable section
open Real
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {p z M : ℝ}

theorem set_tail_point (hp : 0 < p) (hl : p ≤ 1/2) (small : Fintype.card C*p < 1)
    (T : Labels C → Labels C → ℝ) (a : Labels C) (hm : 1 ≤ M)
    (np : ∀ b, 0 ≤ bareInput p T a z b) (d n : ℕ) (I J : Finset (Option C)) :
    (if 2*n ≤ I.card+J.card then setCost p d T a z M I J else 0) ≤
      exp 2 * (((d+1:ℕ):ℝ)*maskVariation p T a)^2 *
        (weightTail (2*M*exp 1) n I.card J.card *
          exp (-((d+1:ℕ):ℝ)*(1-avoidPair Prod.fst Prod.snd (bareInput p T a z) I J))) := by
  have u : 0 < M := by linarith
  have v : 0 ≤ pinGradient p T a M I J :=
    Finset.sum_nonneg fun t _ => div_nonneg (abs_nonneg _) (by positivity)
  have h := gradient_crude hp hl small T a hm I J
  unfold weightTail
  split
  next h' =>
    unfold setCost
    dsimp only
    rw [bare_avoid T a np I J,mul_pow (2*M) (exp 1),mul_pow (2:ℝ) M,← exp_natCast_mul,mul_one,
      sub_eq_add_neg,exp_add,exp_add,neg_mul]
    convert mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg (d+1)) v)
        (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (d+1))) 2)
      (show 0 ≤ 2^(I.card+J.card) * (M^(I.card+J.card) *
        (exp 2 * exp ((I.card+J.card:ℕ):ℝ) *
          exp (-(((d+1:ℕ):ℝ)*(1-avoidPair Prod.fst Prod.snd (bareInput p T a z) I J))))) by
        positivity) using 1 <;> ring
  next => simp

end Response.Regular
