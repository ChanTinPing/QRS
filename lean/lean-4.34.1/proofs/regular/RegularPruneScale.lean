module

public import RegularPruneIdentity
@[expose] public section

/-! Payment of the absolute expansion estimate on the actual first-moment scale. -/
open Finset Filter Real Equiv Response.ER.Warning
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit.Planted
open Marked Residual Twin

variable {k d n m : ℕ} {p : ℝ} (τ : (n : ℕ) → socket n (d+1) → socket n (d+1))
    (φ : Fin m × Bool ≃ socket n (d+1)) (hτ : ∀ a b, τ n (φ (a,b)) = φ (a,!b))

theorem scale_eq (g : FixedInput (Fin k) d p) (φ : Fin m × Bool ≃ socket n (d+1)) :
    q p k ^ m * exp (n*Low.rate k (d+1) p) = Z p k (d+1) ^ n := by
  have hp := g.star_pos
  have hq := g.qpos
  rw [Fintype.card_fin] at hp hq
  have h := Fintype.card_congr φ
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin] at h
  have e : (m:ℝ)*2 = n*((d+1:ℕ):ℝ) := by exact_mod_cast h
  rw [← exp_log (pow_pos hq m),← exp_log (pow_pos hp n),← exp_add,log_pow,log_pow,Low.rate]
  congr 1
  linarith only [congrArg (fun x => x * log (q p k)) e]

theorem normalized_change (g : FixedInput (Fin k) d p) (φ : Fin m × Bool ≃ socket n (d+1))
    (hc : 0 < singleConstant k d p) {b t : ℝ} (h : q p k ^ m * b ≤ Z p k (d+1) ^ n * t) :
    b / (exp (n*Low.rate k (d+1) p) * singleConstant k d p) ≤ t / singleConstant k d p := by
  have hq := g.qpos
  rw [Fintype.card_fin] at hq
  rw [← div_div]
  refine div_le_div_of_nonneg_right ((div_le_iff₀ (exp_pos _)).mpr ?_) hc.le
  apply le_of_mul_le_mul_left _ (pow_pos hq m)
  rw [mul_comm t,← mul_assoc,scale_eq g φ]
  exact h

include hτ in
theorem tested_total (p : ℝ) (ε : ℕ → ℝ) (hc : 0 < singleConstant k d p)
    (ok : ∀ x ∈ supportSet k d p ε n, viable x) :
    testedMean φ (supportSet k d p ε n) (fun _ _ _ => True) /
      (exp (n*Low.rate k (d+1) p) * singleConstant k d p) =
      ∑ ω, density (τ n) Prod.swap portPair (singleTilt k d p ε n) ω := by
  have no (ω : Sample (Star k (d+1)) n (d+1)) : ¬event τ (fun _ _ _ => False) ω := by
    obtain ⟨x,σ⟩ := ω
    obtain ⟨σ,rfl⟩ := φ.permCongr.surjective σ
    exact fun h => (event_grouped τ φ hτ _ _ _).mp h
  simpa only [no,↓reduceIte,not_false_eq_true] using
    (tested_identity τ φ hτ p ε hc ok (fun _ _ _ => False)).symm

end Response.Regular.PairingLimit.Planted
