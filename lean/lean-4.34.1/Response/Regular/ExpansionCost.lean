module

public import Response.Regular.PlantedExpansion
public import Response.Regular.PolynomialPayment
@[expose] public section

open Finset Real Equiv Filter Topology Response.ER
open scoped Classical
noncomputable section
namespace Response.Regular

theorem expansion_cost (k d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ N : ℕ in atTop, ∀ {E V : Type} [Fintype E] [Fintype V]
      (_ : E × Bool ≃ V × Fin d) {η : ℝ} {r : ℕ},
      Fintype.card V = N → d * η ≤ ρ/2 → ρ*N ≤ r →
      tapeError E (Option (Fin k)) η * ((1/2:ℝ)^r * 2) ≤ exp (N*(-ρ/8)) := by
  let m := Fintype.card (Option (Fin k) × Option (Fin k))
  filter_upwards [polynomial_payment (by linarith : -ρ/4 < -ρ/8) m d,
    eventually_ge_atTop 1] with N pay hn
  intro E V _ _ φ η r size cap rad
  have eq : (Fintype.card (E × Bool):ℝ) = d * N := by
    rw [Fintype.card_congr φ,Fintype.card_prod,size,Fintype.card_fin,Nat.cast_mul,mul_comm]
  have dbl : (Fintype.card E:ℝ)*2 = d*N := by
    simpa only [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat] using eq
  have lg : 1/2 ≤ log 2 := by
    have h := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h
    linarith
  have x : exp (Fintype.card E*η) * (1/2:ℝ)^r ≤ exp (N*(-ρ/4)) := by
    rw [one_div,inv_pow,← exp_log (by positivity : 0 < ((2:ℝ)^r)⁻¹),
      ← exp_add,log_inv,log_pow]
    exact exp_le_exp.mpr (by linarith only [congrArg (· * η) dbl,
      mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg (α:=ℝ) N),
      mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg (α:=ℝ) r),rad])
  have p : 2 ≤ ((N:ℝ)+1)^m := by
    have y : 1 ≤ m := by simp [m]
    have a : 1 ≤ (N:ℝ) := by exact_mod_cast hn
    exact le_trans (by linarith : 2 ≤ ((N:ℝ)+1)^1)
      (pow_le_pow_right₀ (by linarith) y)
  unfold tapeError
  rw [eq]
  refine le_trans ?_ pay
  rw [mul_comm _ 2,mul_left_comm _ 2,mul_assoc _ (exp _) _]
  exact mul_le_mul p (mul_le_mul_of_nonneg_left x (by positivity)) (by positivity) (by positivity)

end Response.Regular
