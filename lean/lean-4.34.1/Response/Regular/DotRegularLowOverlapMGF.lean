module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Response.Regular.LowDegree

/-- Hypergeometric overlap probabilities for two choices from one row
of D actual sockets with two distinguished sockets. -/
def overlapWeight (D : ℝ) : Fin 3 → ℝ :=
  ![(D-2)*(D-3)/(D*(D-1)),4*(D-2)/(D*(D-1)),2/(D*(D-1))]

/-- The hypergeometric probability generating function is dominated by
the binomial one on both sides of t=1, hence for positive or negative
Chernoff parameters. -/
theorem hypergeom_two_overlap_pgf (D t : ℝ) (hD : 2 ≤ D) :
    (∑ i : Fin 3, overlapWeight D i * t^i.val) ≤ (1-2/D+(2/D)*t)^2 := by
  have dp : 0 < D := by linarith
  have d1 : 0 < D-1 := by linarith
  have qsmall : 2/(D*(D-1)) ≤ (2/D)^2 := by
    rw [div_pow]
    apply (div_le_div_iff₀ (mul_pos dp d1) (pow_pos dp _)).2
    norm_num
    nlinarith [mul_nonneg dp.le (sub_nonneg.mpr hD)]
  have he :
      (∑ i : Fin 3, overlapWeight D i * t^i.val) =
        1 + 2*(2/D)*(t-1) + (2/(D*(D-1)))*(t-1)^2 := by
    rw [Fin.sum_univ_three]
    norm_num [overlapWeight]
    field_simp [dp.ne',d1.ne']
    ring
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_right qsmall (sq_nonneg (t-1))]

end Response.Regular.LowDegree
