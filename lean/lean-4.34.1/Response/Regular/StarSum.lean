module

public import Response.Regular.Sparse
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {B : Type*} [Fintype B]

/-- A centred linear term with a tunable share of the entropy.
No absolute continuity in the reverse direction is needed. -/
theorem centred_derivative (r μ J : B → ℝ) {t : ℝ} (ht : 0 < t)
    (hr : ∀ b, 0 ≤ r b) (hm : ∀ b, 0 < μ b) (hj : ∑ b, μ b * J b = 0) :
    (∑ b, r b * J b) ≤ t*(∑ b, cost (r b) (μ b)) +
      (1/(2*t)) * ∑ b, (r b + μ b)*J b^2 := by
  have point (b : B) : r b * J b - μ b * J b ≤
      t * cost (r b) (μ b) + 1/(2*t) * ((r b+μ b)*J b^2) := by
    have h := local_cost (hr b) (hm b)
    have d : 0 < r b + μ b := add_pos_of_nonneg_of_pos (hr b) (hm b)
    apply le_of_mul_le_mul_left _ (mul_pos (show 0 < 2*t by positivity) d)
    have eq : 2*t*(r b+μ b)*(1/(2*t)*((r b+μ b)*J b^2)) = ((r b+μ b)*J b)^2 := by
      field_simp
    rw [mul_add (2*t*(r b+μ b)),eq]
    nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg t),
      sq_nonneg (t*(r b-μ b)-(r b+μ b)*J b)]
  have g := Finset.sum_le_sum (s:=Finset.univ) fun b _ => point b
  rwa [Finset.sum_sub_distrib,hj,sub_zero,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum] at g

/-- Use z = 1/sqrt(m) in the quadratic remainder. -/
theorem quadratic_split {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1) (s x y : ℝ) :
    (s+z^2)*x^2 + z^2*x*y + z^4*y^2 ≤
      s*x^2 + (3/2*z)*x^2 + (3/2*z^3)*y^2 := by
  have m := mul_nonneg hz (sq_nonneg (x-z*y))
  have u := mul_le_mul_of_nonneg_right (show z^2 ≤ z by nlinarith) (sq_nonneg x)
  have v := mul_le_mul_of_nonneg_right hu (show 0 ≤ z^3*y^2 by positivity)
  linarith only [m,u,v]

/-- Warning II §6. The local remainder may include an irregular-row
charge E, so the derivative is summed over all rows. -/
theorem star_sum (r μ G J A V s E : B → ℝ) {z C t : ℝ}
    (ht : 0 < t) (hz : 0 ≤ z) (hu : z ≤ 1) (hc : 0 ≤ C)
    (hr : ∀ b, 0 ≤ r b) (hm : ∀ b, 0 < μ b) (hj : ∑ b, μ b * J b = 0)
    (rem : ∀ b, log (G b) - J b ≤ E b +
      C*((s b+z^2)*(V b)^2 + z^2*V b*A b + z^4*(A b)^2)) :
    (∑ b, r b * log (G b)) ≤
      t*(∑ b, cost (r b) (μ b)) + (1/(2*t))*(∑ b, (r b+μ b)*(J b)^2) +
      (∑ b, r b*E b) + C*((∑ b, r b*s b*(V b)^2) +
        (3/2*z)*(∑ b, r b*(V b)^2) + (3/2*z^3)*(∑ b, r b*(A b)^2)) := by
  have row (b : B) : r b * log (G b) ≤
      r b * J b + r b * E b + C*(r b*s b*(V b)^2 +
        (3/2*z)*(r b*(V b)^2) + (3/2*z^3)*(r b*(A b)^2)) := by
    have u := (rem b).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (quadratic_split hz hu (s b) (V b) (A b)) hc) _)
    linarith only [mul_le_mul_of_nonneg_left u (hr b)]
  have g := Finset.sum_le_sum (s:=Finset.univ) fun b _ => row b
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at g
  linarith only [g,centred_derivative r μ J ht hr hm hj]

end Response.Regular
