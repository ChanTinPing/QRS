module

public import TrueFourCycleHigherOffRankCenteredReadout
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators Classical
noncomputable section

/-- On the same forecast-density window, all missing passive factors
make up the exact missing powers from the physically induced seed. -/
theorem higher_off_same_density_eight_powers {n p q : ℝ} {r ell : ℕ}
    (hn : 1≤n) (hp : 0≤p ∧ p≤n^(-49/100:ℝ))
    (hq : 0≤q ∧ q≤n^(-49/100:ℝ)) (hCount : 4≤r+ell) :
    p^(r+4)*q^ell ≤ n^(-392/100:ℝ) := by
  have hn0 : 0≤n := by linarith
  have hn' : 0<n := by linarith
  have hp' := pow_le_pow_left₀ hp.1 hp.2 (r+4)
  have hq' := pow_le_pow_left₀ hq.1 hq.2 ell
  calc
    _ ≤ (n^(-49/100:ℝ))^(r+4)*(n^(-49/100:ℝ))^ell :=
      mul_le_mul hp' hq' (pow_nonneg hq.1 _) (pow_nonneg (Real.rpow_nonneg hn0 _) _)
    _ = n^((-49/100:ℝ)*(r+4+ell)) := by
      rw [←pow_add,←Real.rpow_natCast,←Real.rpow_mul hn0]
      push_cast
      rfl
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le hn
      have hc : (4:ℝ)≤(r:ℝ)+ell := by exact_mod_cast hCount
      nlinarith only [hc]

theorem higher_off_fixed_cell_power_budget {n p q mass : ℝ} {r ell : ℕ}
    (hn : 1≤n) (hp : 0≤p ∧ p≤n^(-49/100:ℝ))
    (hq : 0≤q ∧ q≤n^(-49/100:ℝ)) (hCount : 4≤r+ell)
    (hMass : mass≤n^(113/100:ℝ)*p^(r+4)) :
    mass*q^ell ≤ n^(-279/100:ℝ) := by
  have hn0 : 0<n := by linarith
  calc
    _ ≤ n^(113/100:ℝ)*(p^(r+4)*q^ell) := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right hMass (pow_nonneg hq.1 _)
    _ ≤ n^(113/100:ℝ)*n^(-392/100:ℝ) :=
      mul_le_mul_of_nonneg_left (higher_off_same_density_eight_powers hn hp hq hCount) (by positivity)
    _ = _ := by rw [←Real.rpow_add hn0]; norm_num

/-- With ≤n⁴ ordered labels and a bounded number of sector/cell
possibilities per label, the physical signed numerator costs n^1.21. -/
theorem higher_off_cell_roster_power_budget {I C : Type*} [Fintype I] [Fintype C]
    {n K : ℝ} (hn : 1≤n) (hI : (Fintype.card I:ℝ)≤n^4)
    (hC : (Fintype.card C:ℝ)≤K)
    (m : I→C→ℝ) (hM : ∀ i c,m i c≤n^(-279/100:ℝ)) :
    ∑ i,∑ c,m i c ≤ K*n^(121/100:ℝ) := by
  have hn' : 0<n := by linarith
  calc
    _ ≤ ∑ i : I,∑ c : C,n^(-279/100:ℝ) := by
      exact Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun c _=>hM i c))
    _ = (Fintype.card I:ℝ)*(Fintype.card C:ℝ)*n^(-279/100:ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul,mul_assoc]
    _ ≤ n^4*K*n^(-279/100:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hI hC (by positivity) (by positivity)) (by positivity)
    _ = _ := by
      rw [show n^4*K*n^(-279/100:ℝ)=K*(n^4*n^(-279/100:ℝ)) by ring,
        ←Real.rpow_natCast n 4,←Real.rpow_add hn']
      norm_num

#print axioms higher_off_fixed_cell_power_budget
#print axioms higher_off_cell_roster_power_budget
end
end JSP960.TrueFourCycle
