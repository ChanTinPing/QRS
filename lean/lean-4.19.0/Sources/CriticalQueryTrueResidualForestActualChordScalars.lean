module

public import CriticalQueryTrueResidualForestActualLocalBudget
public import Mathlib.Data.Nat.Choose.Bounds
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section
variable {X : Type*}

theorem forest_local_chord_pairs_le_mass_sq (t : ForestShape) :
    (forestChordPairs t).card≤t.mass^2 := by
  rw [forest_chord_pairs_card]
  exact (Nat.sub_le _ _).trans (Nat.choose_le_pow _ _)

theorem forest_chord_power_factor_bound (k x : ℝ) (hk : 0<k) (hx : 0≤x)
    (hWin : k^2*x≤1) (m : ℕ) :
    k^(2*m+2)*x^(m+1)≤k^2*x ∧ k^(2*m+1)*x^(m+1)≤k*x := by
  have h0 : 0≤k^2*x := by positivity
  have hP := pow_le_pow_left₀ h0 hWin m
  rw [one_pow] at hP
  constructor
  · have ht := mul_le_mul_of_nonneg_left hP h0
    rw [mul_one] at ht
    refine le_trans ?_ ht
    have h1 : k^(2*m+2)*x^(m+1)=(k^2*x)*(k^2*x)^m := by
      rw [mul_pow,←pow_mul,pow_succ x,pow_add k (2*m) 2]
      ring
    exact h1.le
  · have h1 : k^(2*m+1)*x^(m+1)=(k*x)*(k^2*x)^m := by
      rw [mul_pow,←pow_mul,pow_succ x,pow_succ k]
      ring
    rw [h1]
    exact (mul_le_mul_of_nonneg_left hP (mul_nonneg hk.le hx)).trans_eq (mul_one _)

theorem forest_chord_choose_factors (t : ForestShape) (k p : ℝ)
    (hk : k=(t.mass:ℝ)) (hk0 : 0<k) (hp : 0≤p) (hWin : k^2*p≤1) (m : ℕ) :
    (((forestChordPairs t).card.choose (m+1):ℕ):ℝ)*p^(m+1) ≤ k^2*p ∧
    (((forestChordPairs t).card.choose (m+1):ℕ):ℝ)*p^m ≤ k^2 := by
  have hC : (((forestChordPairs t).card.choose (m+1):ℕ):ℝ)≤k^(2*m+2) := by
    have h1 := (Nat.choose_le_pow (forestChordPairs t).card (m+1)).trans
      (Nat.pow_le_pow_left (forest_local_chord_pairs_le_mass_sq t) (m+1))
    rw [hk,show 2*m+2=2*(m+1) by omega,pow_mul]
    exact_mod_cast h1
  refine ⟨(mul_le_mul_of_nonneg_right hC (pow_nonneg hp _)).trans
    (forest_chord_power_factor_bound k p hk0 hp hWin m).1,?_⟩
  have h0 : 0≤k^2*p := by positivity
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hWin m) (sq_nonneg k)
  rw [one_pow,mul_one,mul_pow,←pow_mul,←mul_assoc,←pow_add] at hh
  exact (mul_le_mul_of_nonneg_right hC (pow_nonneg hp _)).trans (by
    have he : 2*m+2=2+2*m := by omega
    rwa [he])

end
end JSP960.CriticalQuery.Predictable

