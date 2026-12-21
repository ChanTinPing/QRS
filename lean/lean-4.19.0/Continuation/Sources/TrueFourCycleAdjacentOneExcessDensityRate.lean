module

-- Uncompiled: occupied diagonal contributes the fifth rim-or-missing power.
public import TrueFourCycleHigherOffSameDensityCellRate
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators Classical
noncomputable section

/-- On the same forecast-density window, all missing passive factors
make up the exact missing powers from the physically induced seed. -/
theorem adjacent_first_excess_same_density_eight_powers {n p q : ℝ} {r ell : ℕ}
    (hn : 1≤n) (hp : 0≤p ∧ p≤n^(-49/100:ℝ))
    (hq : 0≤q ∧ q≤n^(-49/100:ℝ)) (hCount : 5≤r+ell) :
    p^(r+3)*q^ell ≤ n^(-392/100:ℝ) := by
  have hn0 : 0≤n := by linarith
  have hn' : 0<n := by linarith
  have hp' := pow_le_pow_left₀ hp.1 hp.2 (r+3)
  have hq' := pow_le_pow_left₀ hq.1 hq.2 ell
  calc
    _ ≤ (n^(-49/100:ℝ))^(r+3)*(n^(-49/100:ℝ))^ell :=
      mul_le_mul hp' hq' (pow_nonneg hq.1 ell) (pow_nonneg (Real.rpow_nonneg hn0 _) (r+3))
    _ = n^((-49/100:ℝ)*(r+3+ell)) := by
      rw [←pow_add,←Real.rpow_natCast,←Real.rpow_mul hn0]
      push_cast
      rfl
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le hn
      have hc : (5:ℝ)≤(r:ℝ)+ell := by exact_mod_cast hCount
      nlinarith only [hc]

theorem adjacent_first_excess_fixed_cell_power_budget {n p q mass : ℝ} {r ell : ℕ}
    (hn : 1≤n) (hp : 0≤p ∧ p≤n^(-49/100:ℝ))
    (hq : 0≤q ∧ q≤n^(-49/100:ℝ)) (hCount : 5≤r+ell)
    (hMass : mass≤n^(113/100:ℝ)*p^(r+3)) :
    mass*q^ell ≤ n^(-279/100:ℝ) := by
  have hn0 : 0<n := by linarith
  calc
    _ ≤ n^(113/100:ℝ)*(p^(r+3)*q^ell) := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right hMass (pow_nonneg hq.1 ell)
    _ ≤ n^(113/100:ℝ)*n^(-392/100:ℝ) :=
      mul_le_mul_of_nonneg_left (adjacent_first_excess_same_density_eight_powers hn hp hq hCount) (by positivity)
    _ = _ := by rw [←Real.rpow_add hn0]; norm_num

#print axioms adjacent_first_excess_fixed_cell_power_budget
end
end JSP960.TrueFourCycle
