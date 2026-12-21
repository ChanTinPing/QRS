module

public import Response.SATSign.FaceHighOuter
@[expose] public section
/-!
# Interpolation in the prior survival probability

No conditional measure is introduced. Interpolate the two node slopes
together with their score, paying for mismatched slopes once.
-/

noncomputable section
namespace Response.SATSign.Tagged
open Set

theorem root_concave {a b x y z w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 ≤ w)
    (he : z^2 = a*x^2+b*y^2) :
    a*(x-w/x) + b*(y-w/y) ≤ z - w/z := by
  let m := a*x+b*y
  have hm : 0 < m := by
    dsimp [m]
    rcases ha.eq_or_lt with h|h
    · have hb' : 0 < b := by linarith
      positivity
    · positivity
  have hmz : m ≤ z := by
    have he' : z^2-m^2 = a*b*(y-x)^2 := by
      rw [he];unfold m
      linear_combination -(a*x^2+b*y^2)*hab
    exact (sq_le_sq₀ hm.le hz.le).mp (sub_nonneg.mp (by rw [he']; positivity))
  have hh : (a*(w/x)+b*(w/y))-w/m = w*a*b*(y-x)^2/(x*y*m) := by
    have h2 : (a+b)^2 = 1 := by rw [hab];norm_num
    field_simp
    unfold m
    linear_combination w*x*y*h2
  have hr := div_le_div_of_nonneg_left hw hm hmz
  have hh' : 0 ≤ (a*(w/x)+b*(w/y))-w/m := by rw [hh];positivity
  unfold m at hmz
  linarith only [hmz,hh',hr]

def node (A : ℝ → ℝ → ℝ) (x y L : ℝ) := A (x^2) y+x-y/x+L*(y^2-x^2)

theorem outer_chord {A : ℝ → ℝ → ℝ} {a b x y z w L R H l r : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 ≤ w)
    (he : z^2 = a*x^2+b*y^2)
    (hi : x ≤ y) (hH : 0 ≤ H)
    (hA : a*A (x^2) w + b*A (y^2) w - A (z^2) w ≤ a*b*(y^2-x^2)^2/2 * H)
    (hl : l ≤ node A x w L) (hr : r ≤ node A y w R) :
    min l r - max (L-R) 0 * (y^2-x^2)/4 - H*(y^2-x^2)^2/8 ≤
      node A z w (a*L+b*R) := by
  have t := root_concave ha hb hab hx hy hz hw he
  have hm : min l r ≤ a*node A x w L + b*node A y w R := by
    conv_lhs => rw [← one_mul (min l r),← hab,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hl) ha)
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hr) hb)
  have hm' : a*b ≤ 1/4 := by nlinarith only [sq_nonneg (a-b),congrArg (·^2) hab]
  have hm'' : a*b*(L-R) ≤ 1/4 * max (L-R) 0 :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg ha hb)).trans
      (mul_le_mul_of_nonneg_right hm' (le_max_right _ _))
  have he' : a*(L*(w^2-x^2))+b*(R*(w^2-y^2))-(a*L+b*R)*(w^2-z^2)
      = a*b*(L-R)*(y^2-x^2) := by
    rw [he]
    linear_combination (a*L*x^2+b*R*y^2)*hab
  have hpay := mul_le_mul_of_nonneg_right hm'' (sub_nonneg.2 (pow_le_pow_left₀ hx.le hi 2))
  have hcost := mul_le_mul_of_nonneg_right hm' (mul_nonneg hH (sq_nonneg (y^2-x^2)))
  unfold node at hm ⊢
  linarith only [t,hm,he',hpay,hcost,hA]

theorem small_slope {x y : ℝ} (hx : 0 < x) :
    (y-y^2)/x ≤ 1-x+(y^2-x^2)*(1/(2*x^2)-1/x) := by
  field_simp
  linarith only [sq_nonneg (y-x)]

theorem to_dust {A : ℝ → ℝ → ℝ} {x y L e : ℝ} (hx : 0 < x) (h : -e ≤ node A x y L) :
    (y-y^2)/x ≤ A (x^2) y+e+(y^2-x^2)*(L-1/x) := by
  have he : (y-y^2)/x = y/x-x-(y^2-x^2)*(1/x) := by field_simp;ring
  unfold node at h
  rw [he]
  linarith only [h]

#print axioms outer_chord
end Response.SATSign.Tagged
