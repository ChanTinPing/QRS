module

public import Response.Regular.ProfileMean
public import Response.Regular.PolynomialPayment
@[expose] public section

open Finset Real Filter Topology
open scoped Classical
noncomputable section
namespace Response.Regular

theorem profile_payment (a b d : ℕ) {μ ε : ℝ} (h : μ < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, M ≤ d*N → ∀ η : ℝ, η ≤ μ →
      ∀ T : ℝ, 1 ≤ ((N:ℝ)+1)^a * (exp (N*η) * (((M:ℝ)+1)^b * T)) →
      exp (N*(-ε)) ≤ T := by
  filter_upwards [polynomial_payment h (a+b) d] with N g
  intro M hm η le T low
  let L := ((N:ℝ)+1)^a * (((M:ℝ)+1)^b * exp (N*η))
  have t : 1 ≤ L * T := by unfold L; linarith only [low]
  have yp : 0 < T := pos_of_mul_pos_right (zero_lt_one.trans_le t) (by unfold L; positivity)
  have bound : L ≤ exp (N*ε) := by
    have e : (M:ℝ) ≤ d*N := by exact_mod_cast hm
    refine le_trans ?_ g
    refine mul_le_mul (pow_le_pow_right₀ (by simp <;> positivity) (Nat.le_add_right _ _)) ?_
      (by positivity) (by positivity)
    exact mul_le_mul ((pow_le_pow_left₀ (by positivity)
      (add_le_add e (le_refl 1)) b).trans (pow_le_pow_right₀ (by simp <;> positivity) (Nat.le_add_left _ _)))
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg N)))
      (exp_pos _).le (by positivity)
  apply le_of_mul_le_mul_left _ (exp_pos (N*ε))
  rw [← exp_add,mul_neg,add_neg_cancel,exp_zero]
  exact t.trans (mul_le_mul_of_nonneg_right bound yp.le)

theorem profile_first {C : Type} [Fintype C] [LinearOrder C] {n : ℕ} {p : ℝ}
    (g : FixedInput C n p) {μ ε : ℝ} (h : μ < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E],
      Fintype.card V = N → ∀ {η : ℝ}, η ≤ μ → ∀ (P : StarProfile V E g η)
      (φ : E × Bool ≃ V × Fin (n+1)),
      Z p (Fintype.card C) (n+1)^N * exp (N*(-ε)) ≤
      q p (Fintype.card C)^Fintype.card E *
        testedMean φ (typeSet V P.t) (fun _ _ _ => True) := by
  filter_upwards [profile_payment (Fintype.card (StarWord C (n+1)))
    (Fintype.card (Option C × Option C)) (n+1) h] with N result
  intro V E _ _ _ _ size η le P φ
  subst N
  have eq := Fintype.card_congr φ
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,mul_comm
    (Fintype.card V)] at eq
  have t := result (Fintype.card E) (by omega) η le _ (P.lower_mean φ)
  rw [mul_comm]
  exact (le_div_iff₀ (pow_pos g.star_pos _)).mp t

end Response.Regular
