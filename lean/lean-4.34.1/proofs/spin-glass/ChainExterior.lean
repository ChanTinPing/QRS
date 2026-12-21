module

public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic.Linarith
@[expose] public section

/-!
# The exterior variance on an interval

For the interval [0,L), the exterior sites -1-k and L+k have distances
i+1+k and L-i+k from site i. Each summand below counts both sides.
-/

namespace ChainExterior
open Real
noncomputable section

variable {L : ℕ} {σ : ℝ}

def var (σ : ℝ) (i : Fin L) : ℝ :=
  ∑' k : ℕ, ((((i.val+1+k : ℕ) : ℝ)^(-σ))^2 + (((L-i.val+k : ℕ) : ℝ)^(-σ))^2)

theorem side_sum (hσ : 1/2 < σ) {r : ℕ} (hr : 0 < r) :
    Summable (fun k : ℕ => (((r+k : ℕ) : ℝ)^(-σ))^2) := by
  have hs := Real.summable_nat_rpow.mpr (show (-σ) * (2 : ℕ) < -1 by push_cast; linarith)
  have ht := hs.comp_injective (show Function.Injective (fun k => r + k)
    from fun _ _ h => Nat.add_left_cancel h)
  exact ht.congr fun k => rpow_mul_natCast
    (le_of_lt (show (0 : ℝ) < ((r+k : ℕ) : ℝ) by positivity)) _ _

theorem square_sum (hσ : 1/2 < σ) (i : Fin L) :
    Summable (fun k : ℕ =>
      (((i.val+1+k : ℕ) : ℝ)^(-σ))^2 + (((L-i.val+k : ℕ) : ℝ)^(-σ))^2) :=
  (side_sum hσ (Nat.succ_pos i.val)).add (side_sum hσ (Nat.sub_pos_of_lt i.isLt))

theorem var_nonneg (σ : ℝ) (i : Fin L) : 0 ≤ var σ i :=
  tsum_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Keep only the first L exterior sites on the right. -/
theorem var_floor (hσ : 1/2 < σ) (i : Fin L) :
    (√(L : ℝ) * (2 * (L : ℝ))^(-σ))^2 ≤ var σ i := by
  let s (k : ℕ) := (((i.val+1+k : ℕ) : ℝ)^(-σ))^2 + (((L-i.val+k : ℕ) : ℝ)^(-σ))^2
  have h (k : ℕ) (hk : k ∈ Finset.range L) : ((2 * (L : ℝ))^(-σ))^2 ≤ s k := by
    have hi := i.isLt
    have hl := Finset.mem_range.mp hk
    have hp : (0 : ℝ) < ((L-i.val+k : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < L-i.val+k by omega)
    have he : ((L-i.val+k : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by
      exact_mod_cast (show L-i.val+k ≤ 2*L by omega)
    exact (pow_le_pow_left₀ (by positivity)
      (rpow_le_rpow_of_nonpos hp he (by linarith : -σ ≤ 0)) 2).trans
        (le_add_of_nonneg_left (sq_nonneg _))
  have ht : Summable s := square_sum hσ i
  have hl := (Finset.sum_le_sum h).trans (ht.sum_le_tsum _
    (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)))
  rw [mul_pow, sq_sqrt (by positivity)]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hl
  exact hl

end

end ChainExterior
