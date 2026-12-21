module

public import FVTailBand
@[expose] public section

/-!
# Variance in the two rays beyond a radius

The tail is the sum of the actual second moments of all omitted bonds.
It is independent of the position, the interval and its exterior.
-/

namespace FVTail
open MeasureTheory Real Filter
open scoped Topology
noncomputable section

def row (ν : Measure ℝ) (β σ : ℝ) (n : ℕ) :=
  2 * (decay β σ n ^ 2 * ∫ x, x^2 ∂ν)

def tail (ν : Measure ℝ) (β σ : ℝ) (r : ℕ) := ∑' k, row ν β σ (k+r)

variable {ν : Measure ℝ} {β σ : ℝ}

theorem row_sum (ν : Measure ℝ) (β : ℝ) (hs : 1/2 < σ) :
    Summable (row ν β σ) := by
  have h : Summable (fun k : ℕ => ((k:ℝ)^(-σ))^2) := by
    have he (k : ℕ) : ((k:ℝ)^(-σ))^2 = (k:ℝ)^(-σ * 2) := by
      rw [← rpow_mul_natCast (by positivity),Nat.cast_ofNat]
    simp_rw [he]
    exact summable_nat_rpow.mpr (by linarith)
  have h' := (summable_nat_add_iff 1).mpr h
  unfold row decay
  simp_rw [mul_pow]
  exact ((h'.mul_left _).mul_right _).mul_left _

theorem tail_pos (hs : 1/2 < σ) (hv : 0 < ∫ x, x^2 ∂ν) (hb : 0 < β) (r : ℕ) :
    0 < tail ν β σ r := by
  refine ((summable_nat_add_iff r).mpr (row_sum ν β hs)).tsum_pos ?_ 0 ?_
  · intro i
    unfold row
    positivity
  · unfold row decay
    positivity

theorem tail_zero (ν : Measure ℝ) (β σ : ℝ) :
    Tendsto (tail ν β σ) atTop (𝓝 0) :=
  tendsto_sum_nat_add (row ν β σ)

theorem le_tail (hs : 1/2 < σ) (hv : 0 < ∫ x, x^2 ∂ν) (β : ℝ) (r M : ℕ) :
    variances ν (coefficient (M := M) β σ r) ≤ tail ν β σ r := by
  have h := (summable_nat_add_iff r).mpr (row_sum ν β hs)
  refine le_trans ?_ (h.sum_le_tsum (Finset.range M) (fun _ _ => ?_))
  · rw [variances,Fintype.sum_prod_type,← Fin.sum_univ_eq_sum_range]
    refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
    simp only [Fintype.sum_bool,coefficient,row,two_mul,add_comm r i.val]
  · unfold row
    positivity

theorem price_zero (ν : Measure ℝ) (β σ ε : ℝ) :
    Tendsto (fun r => tail ν β σ r / ε^2 + √(tail ν β σ r / 2)) atTop (𝓝 0) := by
  have h := tail_zero ν β σ
  simpa only [zero_div,sqrt_zero,zero_add] using (h.div_const (ε^2)).add (h.div_const 2).sqrt

end
end FVTail
