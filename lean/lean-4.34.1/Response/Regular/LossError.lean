module

public import Response.Regular.Expansion
public import Response.Regular.PowerError
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

private theorem ratio_loss {k x y e : ℝ} (hk : 0 < k) (he : 0 ≤ e) (hs : e ≤ 1/20)
    (hi : 1/k ≤ e) (hx : |k*x-1| ≤ e) (hL : |k^2*(x-y)-1/2| ≤ 2*e) :
    |k*log (x/y)-1/2| ≤ 4*e := by
  obtain ⟨l,u⟩ := abs_le.mp hx
  obtain ⟨a,b⟩ := abs_le.mp hL
  have t : k*(x-y) ≤ e := by
    apply le_of_mul_le_mul_left _ hk
    rw [div_le_iff₀ hk] at hi
    linarith
  have px : 0 < x := pos_of_mul_pos_right (show 0 < k*x by linarith) hk.le
  have py : 0 < y := pos_of_mul_pos_right (show 0 < k*y by linarith) hk.le
  obtain ⟨c,d⟩ := log_box px py
  have v := (div_le_iff₀ px).mp c
  have w := (le_div_iff₀ py).mp d
  have q : 1-2*e ≤ k*y := by linarith
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_right _ (mul_pos hk px)
    linarith only [a,mul_le_mul_of_nonneg_left v (sq_nonneg k),
      mul_le_mul_of_nonneg_left (show k*x ≤ 1+e by linarith)
        (show 0 ≤ 1/2-4*e by linarith),sq_nonneg e,he]
  · apply le_of_mul_le_mul_right _ (mul_pos hk py)
    linarith only [b,mul_le_mul_of_nonneg_left w (sq_nonneg k),
      mul_le_mul_of_nonneg_left q (show 0 ≤ 1/2+4*e by linarith),
      mul_le_mul_of_nonneg_right hs he,he]

/-- Convert the three rescaled avoidance probabilities into the loss
relative to the first moment, with explicit constants. -/
theorem loss_error {k d : ℕ} {p e : ℝ} (hk : 6 ≤ (k:ℝ))
    (hp : 0 ≤ p) (cap : k*p ≤ 1) (hs : e ≤ 1/20) (hi : 1/(k:ℝ) ≤ e)
    (pw : ∀ n : ℕ, n ≤ 3 → |(k:ℝ)^(2*n)*(1-n*p)^d-1| ≤ e) :
    |k*log (term₁ p k d / Z p k d)-1/2| ≤ 4*e := by
  have a : 0 < (k:ℝ) := by linarith
  have he : 0 ≤ e := (by positivity : 0 ≤ 1/(k:ℝ)).trans hi
  have g := pw 1 (by norm_num)
  norm_num at g
  refine ratio_loss a he hs hi ?_ ?_
  · unfold term₁
    rw [← mul_assoc,← sq]
    exact g
  have u := pw 2 (by norm_num)
  have v := pw 3 (by norm_num)
  norm_num at u v
  have l : 0 ≤ 1 - 1/(k:ℝ) := by linarith
  have t : 0 ≤ 1 - 2/(k:ℝ) := by field_simp; linarith
  have b : |(k:ℝ)^2 * term₂ p k d - 1/2| ≤ e := by
    rw [show (k:ℝ)^2 * term₂ p k d =
      (1-1/(k:ℝ))*((k:ℝ)^4*(1-2*p)^d)/2 by unfold term₂; field_simp]
    obtain ⟨m,n⟩ := abs_le.mp u
    apply abs_le.mpr
    constructor
    · linarith only [mul_le_mul (show 1-e ≤ 1-1/(k:ℝ) by linarith)
        (show 1-e ≤ (k:ℝ)^4*(1-2*p)^d by linarith) (by linarith) l,sq_nonneg e]
    · linarith only [mul_le_mul_of_nonneg_left
        (show (k:ℝ)^4*(1-2*p)^d ≤ 1+e by linarith) l,
        mul_nonneg (by positivity : 0 ≤ 1/(k:ℝ)) (show 0 ≤ 1+e by positivity),he]
  have c : (k:ℝ)^2 * term₃ p k d ≤ e := by
    rw [show (k:ℝ)^2 * term₃ p k d = (1-1/(k:ℝ))*(1-2/(k:ℝ))*
      ((k:ℝ)^6*(1-3*p)^d)*(1/(k:ℝ))/6 by unfold term₃; field_simp]
    have q : (1-1/(k:ℝ))*(1-2/(k:ℝ)) ≤ 1 := by
      refine (mul_le_of_le_one_left t (sub_le_self _ (by positivity))).trans ?_
      exact sub_le_self _ (by positivity)
    have h : (1-1/(k:ℝ))*(1-2/(k:ℝ))*((k:ℝ)^6*(1-3*p)^d) ≤ 6 := by
      linarith only [mul_le_mul_of_nonneg_left (show (k:ℝ)^6*(1-3*p)^d ≤ 6 by
        linarith [(abs_le.mp v).2]) (mul_nonneg l t),q]
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ 1/(k:ℝ) by positivity),hi]
  obtain ⟨m,n⟩ := abs_le.mp b
  have lo := mul_le_mul_of_nonneg_left (Z_third hp k d cap) (sq_nonneg (k:ℝ))
  have up := mul_le_mul_of_nonneg_left (Z_bounds hp k d cap).1 (sq_nonneg (k:ℝ))
  exact abs_le.mpr ⟨by linarith only [m,c,lo], by linarith only [n,he,up]⟩

end Response.Regular
