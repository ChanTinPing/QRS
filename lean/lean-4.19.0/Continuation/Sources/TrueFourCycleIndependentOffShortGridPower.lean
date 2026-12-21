module

public import TrueFourCycleIndependentOffExactAcceptedLogGrid
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section

namespace JSP960.TrueFourCycle
open scoped BigOperators
noncomputable section

/-- Current row width is small by sigma<kappa, rather than by the
different spectral mixing exponent. This is enough even with the
arbitrarily small polynomial norm allowance of the signed semigroup. -/
theorem off_fresh_short_grid_width_power {N h C v κ σ ζ : ℝ}
    (hN : 0<N) (hmin : N^(2*κ)≤h) (hC : 0≤C)
    (hζ : ζ≤C*N^σ/Real.sqrt h) :
    N^v/h+ζ ≤ N^(v-2*κ)+C*N^(σ-κ) := by
  have hh : 0<h := (Real.rpow_pos_of_pos hN _).trans_le hmin
  have hκ : 0<N^κ := Real.rpow_pos_of_pos hN _
  have hSq : (N^κ)^2=N^(2*κ) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hN.le]
    congr 1
    push_cast
    ring
  have hS : N^κ≤Real.sqrt h := by
    calc
      _ = Real.sqrt ((N^κ)^2) := (Real.sqrt_sq hκ.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt (hSq.trans_le hmin)
  have H : N^v/h≤N^(v-2*κ) := by
    calc
      _ ≤ N^v/N^(2*κ) := div_le_div_of_nonneg_left (Real.rpow_nonneg hN.le _)
        (Real.rpow_pos_of_pos hN _) hmin
      _ = _ := by rw [←Real.rpow_sub hN]
  have Z : ζ≤C*N^(σ-κ) := hζ.trans (by
    calc
      _ ≤ C*N^σ/N^κ := div_le_div_of_nonneg_left (mul_nonneg hC (Real.rpow_nonneg hN.le _)) hκ hS
      _ = _ := by rw [mul_div_assoc,←Real.rpow_sub hN])
  exact add_le_add H Z

/-- The stochastic short-field cost already contracted with the
gradient, at each given actual state, can be summed with no source
of extra row powers and no continuous approximation. -/
theorem off_fresh_short_late_grid_budget
    (N m C A v κ σ : ℝ) (L : ℕ) (hN : 0<N) (hC : 0≤C) (hA : 0≤A)
    (hm : 0 < m-3*(L:ℝ)) (h ζ score : ℕ→ℝ)
    (hMin : ∀ i<L,N^(2*κ)≤h i)
    (hWidth : ∀ i<L,ζ i≤C*N^σ/Real.sqrt (h i))
    (hScore : ∀ i<L,score i≤A*(N^v/(h i)+ζ i)) :
    (∑ i∈Finset.range L, 3/(m-3*(i:ℝ))*score i) ≤
      (A*(N^(v-2*κ)+C*N^(σ-κ)))*
        (Real.log m-Real.log (m-3*(L:ℝ))) := by
  apply off_native_accepted_log_weighted m _ L hm (by positivity)
  intro i hi
  exact (hScore i hi).trans (mul_le_mul_of_nonneg_left
    (off_fresh_short_grid_width_power hN (hMin i hi) hC (hWidth i hi)) hA)

end
end JSP960.TrueFourCycle
