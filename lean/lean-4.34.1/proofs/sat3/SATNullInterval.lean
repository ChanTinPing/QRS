module

public import SATMixedMomentEnvelope
@[expose] public section

/-! An exact interval check for the variance price polynomials. -/

namespace Response.SATSign
open Finset

def nullPolynomial {K : Type*} [Semiring K] (n : ℕ) (a : ℕ → K) (x : K) : K :=
  ∑ j ∈ range (n+1), a j*x^j

private def nullTaylorCoeff {K : Type*} [Semiring K] (n : ℕ) (a : ℕ → K)
    (l : K) (j : ℕ) : K :=
  ∑ i ∈ range (n+1), a i*(i.choose j : K)*l^(i-j)

private theorem nullPolynomial_shift (n : ℕ) (a : ℕ → ℝ) (l y : ℝ) :
    nullPolynomial n a (l+y) = nullPolynomial n (nullTaylorCoeff n a l) y := by
  unfold nullPolynomial
  have h (i : ℕ) (hi : i ∈ range (n+1)) :
      a i*(l+y)^i = ∑ j ∈ range (n+1), a i*(i.choose j : ℝ)*l^(i-j)*y^j := by
    rw [add_comm l y, add_pow, mul_sum]
    calc
      _ = ∑ j ∈ range (i+1), a i*(i.choose j : ℝ)*l^(i-j)*y^j := by
        exact sum_congr rfl fun j _ => by ring
      _ = _ := by
        apply sum_subset (range_subset_range.mpr (Nat.succ_le_of_lt (mem_range.mp hi)))
        intro j _ hj
        have hji : i < j := by simp only [mem_range] at hj; omega
        simp only [Nat.choose_eq_zero_of_lt hji, Nat.cast_zero, mul_zero, zero_mul]
  rw [sum_congr rfl h, sum_comm]
  apply sum_congr rfl
  intro j _
  rw [nullTaylorCoeff, sum_mul]

private def boxLower {K : Type*} [Field K] [LinearOrder K] (n : ℕ) (a : ℕ → K) (l h : K) : K :=
  nullTaylorCoeff n a l 0+
    ∑ j ∈ range n, min 0 (nullTaylorCoeff n a l (j+1))*(h-l)^(j+1)

private theorem boxLower_sound (n : ℕ) (a : ℕ → ℝ) {l h x : ℝ} (hl : l ≤ x) (hh : x ≤ h) :
    boxLower n a l h ≤ nullPolynomial n a x := by
  let y := x-l
  have hy : 0 ≤ y := sub_nonneg.mpr hl
  have hy' : y ≤ h-l := sub_le_sub_right hh _
  rw [show x=l+y by unfold y; ring, nullPolynomial_shift, nullPolynomial, boxLower,
    sum_range_succ']
  simp only [pow_zero, mul_one]
  conv_rhs => rw [add_comm]
  apply add_le_add_right
  refine sum_le_sum fun j _ => ?_
  calc
    _ ≤ min 0 (nullTaylorCoeff n a l (j+1))*y^(j+1) :=
      mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hy hy' _) (min_le_left _ _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg hy _)

private theorem ratCast_boxLower (n : ℕ) (a : ℕ → ℚ) (l h : ℚ) :
    ((boxLower n a l h : ℚ) : ℝ) = boxLower n (fun j => (a j : ℝ)) (l : ℝ) (h : ℝ) := by
  unfold boxLower nullTaylorCoeff
  push_cast
  rfl

/-- Check a dyadic interval cover using lower Taylor bounds with exact rationals. -/
def nullPolynomialCheck (n : ℕ) (a : ℕ → ℚ) : ℕ → ℚ → ℚ → Bool
  | 0, l, h => decide (0 ≤ boxLower n a l h)
  | k+1, l, h =>
      if 0 ≤ boxLower n a l h then true
      else nullPolynomialCheck n a k l ((l+h)/2) && nullPolynomialCheck n a k ((l+h)/2) h

theorem nullPolynomialCheck_sound (n : ℕ) (a : ℕ → ℚ) (k : ℕ) {l h : ℚ}
    (hk : nullPolynomialCheck n a k l h = true) {x : ℝ} (hl : (l:ℝ) ≤ x) (hh : x ≤ (h:ℝ)) :
    0 ≤ nullPolynomial n (fun j => (a j : ℝ)) x := by
  have pay {l h : ℚ} (hL : (l:ℝ) ≤ x) (hH : x ≤ (h:ℝ)) (hb : 0 ≤ boxLower n a l h) :
      0 ≤ nullPolynomial n (fun j => (a j : ℝ)) x := by
    have hc : (0:ℝ) ≤ ((boxLower n a l h : ℚ) : ℝ) := by exact_mod_cast hb
    rw [ratCast_boxLower] at hc
    exact hc.trans (boxLower_sound n _ hL hH)
  induction k generalizing l h with
  | zero =>
    exact pay hl hh (of_decide_eq_true hk)
  | succ k ih =>
    unfold nullPolynomialCheck at hk
    split at hk
    · rename_i hB
      exact pay hl hh hB
    · simp only [Bool.and_eq_true] at hk
      rcases le_total x (((l+h)/2:ℚ):ℝ) with hx | hx
      · exact ih hk.1 hl hx
      · exact ih hk.2 hx hh

end Response.SATSign
