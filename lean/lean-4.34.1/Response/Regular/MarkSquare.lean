module

public import Response.Regular.RefinedCost
@[expose] public section

noncomputable section
namespace Response.Regular

def markSquare (h : ℕ) (E D : ℝ) := if h = 1 then 2*E*D else D^2

theorem mark_square_bound {h m r : ℕ} {E D ρ : ℝ} (he : 0 ≤ E) (hd : 0 ≤ D)
    (lo : 0 ≤ ρ) (hi : ρ ≤ 1) (deg : m+h ≤ r) (zero : h = 0 → D ≤ E) :
    ρ^r * markSquare h E D ≤ ρ^m * (E^2 + ρ^2 * D^2) := by
  have n : 0 ≤ markSquare h E D := by unfold markSquare; split <;> positivity
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one lo hi deg) n).trans ?_
  rw [pow_add,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg lo _)
  by_cases h0 : h = 0
  · simp only [h0,pow_zero,one_mul,markSquare,Nat.zero_ne_one,↓reduceIte]
    exact le_add_of_le_of_nonneg (pow_le_pow_left₀ hd (zero h0) _) (by positivity)
  by_cases h1 : h = 1
  · simp only [h1,pow_one,markSquare,↓reduceIte]
    nlinarith only [sq_nonneg (E-ρ*D)]
  simp only [markSquare,h1,↓reduceIte]
  exact le_add_of_nonneg_of_le (sq_nonneg _)
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one lo hi (by omega)) (sq_nonneg _))

end Response.Regular
