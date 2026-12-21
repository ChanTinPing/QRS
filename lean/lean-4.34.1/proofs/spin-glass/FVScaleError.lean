module

public import FVScale
@[expose] public section

/-!
# The expected loss at one large interval

Only separated pairs use replacement. The distances of the two sets
in such a pair lie between the chosen radius and the parent length.
We sum the error for the remaining pairs using their mass.
-/
namespace FVScale
open Real Scales
noncomputable section

variable {σ τ t y C x n β m k : ℝ}

/-- The largest permitted coefficient on a separated pair. -/
def top (σ y t : ℝ) := exp (y - σ * ((1 - gap σ)*t))

def localError (σ τ C t : ℝ) :=
  D (τ / 4 * exp (gap σ*t)) + 4*C * exp (-(gap σ*t))

def constant (σ C : ℝ) :=
  25 / √(gap σ/2) + (4*C + 16) / gap σ

theorem top_eq (hb : 0 < β) :
    top σ (log β) t = β * radius σ t ^ (-σ) := by
  unfold top radius
  rw [rpow_def_of_pos (exp_pos _), log_exp, show log β - σ * ((1-gap σ)*t) =
    log β + (1-gap σ)*t * (-σ) by ring, exp_add, exp_log hb]

theorem strength_eq (hb : 0 < β) (hn : 0 < n) :
    τ * (β * n ^ (-σ)) * (size σ (log β) (log n) / 4) =
      τ / 4 * exp (gap σ * log n) := by
  unfold size
  rw [rpow_def_of_pos hn]
  calc
    _ = τ/4 * (exp (log β) * exp (log n * (-σ)) *
      exp ((σ + gap σ)*log n - log β)) := by rw [exp_log hb]; ring
    _ = _ := by rw [← exp_add, ← exp_add]; congr 2; ring

theorem cubic (hs : 1/2 < σ) (hu : σ < 1) (ht : 0 ≤ t)
    (hlarge : y ≤ 2 * σ / 3 * t) :
    size σ y t ^ 2 * top σ y t ^ 3 ≤ exp (-(gap σ*t)) := by
  unfold size top
  rw [← exp_natCast_mul, ← exp_natCast_mul, ← exp_add, exp_le_exp]
  push_cast
  have hd := gap_pos hu
  have hd' : 6 * gap σ ≤ σ / 3 := by unfold gap; linarith
  have hs' := mul_le_mul_of_nonneg_right hu.le (mul_nonneg hd.le ht)
  linarith [mul_le_mul_of_nonneg_right hd' ht]

theorem error_bound (hs : 1/2 < σ) (hu : σ < 1) (hτ : 0 < τ)
    (hC : 0 < C) (hb : 0 < β) (hn : 0 < n) (ht : 0 ≤ log n)
    (hlarge : log β ≤ 2 * σ / 3 * log n)
    (hm : size σ (log β) (log n) / 4 ≤ m) (hk : size σ (log β) (log n) / 4 ≤ k)
    (hm' : m ≤ 2 * size σ (log β) (log n)) (hk' : k ≤ 2 * size σ (log β) (log n)) :
    D (τ * (β * n ^ (-σ)) * √(m*k)) +
      C * (m*k) * (β * radius σ (log n) ^ (-σ)) ^ 3 ≤
      localError σ τ C (log n) := by
  let x := size σ (log β) (log n)
  have hx : 0 < x := exp_pos _
  have hh : x/4 ≤ √(m*k) := by
    apply le_sqrt_of_sq_le
    rw [sq]
    exact mul_le_mul hm hk (by positivity) ((show 0 ≤ x/4 by positivity).trans hm)
  have hh' : m*k ≤ (2*x)*(2*x) :=
    mul_le_mul hm' hk' ((show 0 ≤ x/4 by positivity).trans hk) (by positivity)
  unfold localError
  apply add_le_add
  · apply D_antitone (by positivity)
    rw [← strength_eq hb hn]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  · rw [← top_eq hb]
    have hp : 0 ≤ top σ (log β) (log n) := (exp_pos _).le
    calc
      _ ≤ C * (2*x*(2*x)) * top σ (log β) (log n) ^ 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh' hC.le) (by positivity)
      _ = 4*C * (x^2 * top σ (log β) (log n)^3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (cubic hs hu ht hlarge) (by positivity)

theorem local_nonneg (hC : 0 < C) : 0 ≤ localError σ τ C t := by
  have h : ∀ v : ℝ, 0 ≤ D v := by
    intro v
    unfold D
    split
    · exact zero_le_one
    · rename_i hva
      have hp : 0 < log v := by linarith
      have hq := log_nonneg (show 1 ≤ log v by linarith)
      exact le_min zero_le_one (by positivity)
  exact add_nonneg (h _) (by positivity)

theorem loss_cap (hu : σ < 1) (hτ : 0 < τ) (hC : 0 < C) (hr : Ready σ τ t) :
    localError σ τ C t + 16 * (radius σ t / exp t) ≤ constant σ C / √t := by
  have hd := gap_pos hu
  have ht : 0 < t := by linarith [hr.one]
  have hlog : gap σ/2*t ≤ log (τ/4 * exp (gap σ*t)) := by
    rw [log_mul (by positivity) (by positivity), log_exp]
    linarith [hr.floor]
  have hD := D_tail (hr.tail.trans hlog)
  have hb : D (τ/4 * exp (gap σ*t)) ≤ 25 / √(gap σ/2) / √t := by
    rw [div_div, ← sqrt_mul (by positivity)] -- use the product in the denominator
    exact hD.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) (sqrt_le_sqrt hlog))
  have hsqrt : √t ≤ t := by
    apply sqrt_le_iff.mpr
    exact ⟨ht.le, by nlinarith [hr.one]⟩
  have he : exp (-(gap σ*t)) ≤ 1 / (gap σ*√t) := by
    rw [exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    have he := add_one_le_exp (gap σ*t)
    linarith [mul_le_mul_of_nonneg_left hsqrt hd.le]
  have heq : radius σ t / exp t = exp (-(gap σ*t)) := by
    rw [radius, ← exp_sub]; congr 1; ring
  rw [heq, localError, constant, add_div]
  have hd' := mul_le_mul_of_nonneg_left he (show 0 ≤ 4*C+16 by positivity)
  rw [← mul_div_assoc, mul_one, ← div_div] at hd'
  linarith

end
end FVScale
