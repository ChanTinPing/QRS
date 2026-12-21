module

public import SignedCorrelation
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
@[expose] public section

/-!
# A rational barrier for the threshold estimate

The second derivative vanishes at zero. The curvature correction costs at
most one third of the drift on the positive axis.
-/

namespace PowerTilt
open Real
noncomputable section

def den (z : ℝ) := z^2 + 6*z + 18
def f (z : ℝ) := (3*z + 18) / den z
def df (z : ℝ) := -(3*(z^2 + 12*z + 18)) / den z ^ 2
def ddf (z : ℝ) := 6*z*(z^2 + 18*z + 54) / den z ^ 3

theorem den_pos (z : ℝ) : 0 < den z := by unfold den; nlinarith [sq_nonneg (z+3)]

theorem f_diff (z : ℝ) : HasDerivAt f (df z) z := by
  have h : HasDerivAt den (2*z + 6) z := by
    refine ((((hasDerivAt_pow 2 z).fun_add (hasDerivAt_const_mul 6)).add_const 18)).congr_deriv ?_
    norm_num
  refine (((hasDerivAt_const_mul (x := z) 3).add_const 18).div h (den_pos z).ne').congr_deriv ?_
  unfold df
  rw [show den z = z^2 + 6*z + 18 by rfl]
  ring

theorem df_diff (z : ℝ) : HasDerivAt df (ddf z) z := by
  have h (a : ℝ) : HasDerivAt (fun u : ℝ => u^2 + a*u + 18) (2*z + a) z := by
    refine (((hasDerivAt_pow 2 z).fun_add (hasDerivAt_const_mul a)).add_const 18).congr_deriv ?_
    norm_num
  refine ((((h 12).const_mul 3).neg).div ((h 6).pow 2)
    (pow_ne_zero _ (den_pos z).ne')).congr_deriv ?_
  have hp : z^2 + 6*z + 18 ≠ 0 := (den_pos z).ne'
  unfold ddf den
  simp only [Pi.pow_apply, Pi.neg_apply]
  push_cast
  field_simp
  ring

theorem continuous_f : Continuous f := continuous_iff_continuousAt.mpr
  (fun z => (f_diff z).continuousAt)

theorem continuous_df : Continuous df := continuous_iff_continuousAt.mpr
  (fun z => (df_diff z).continuousAt)

theorem continuous_ddf : Continuous ddf := by
  have hp (z : ℝ) : den z ^ 3 ≠ 0 := pow_ne_zero _ (den_pos z).ne'
  unfold ddf
  apply Continuous.div _ _ hp
  · fun_prop
  · unfold den; fun_prop

theorem f_range {z : ℝ} (hz : 0 ≤ z) : 0 ≤ f z ∧ f z ≤ 1 := by
  unfold f
  constructor
  · unfold den; positivity
  · rw [div_le_iff₀ (den_pos z)]
    unfold den
    nlinarith

theorem f_lower {z : ℝ} (hz : 0 ≤ z) : 3/(z+3) ≤ f z := by
  rw [f, div_le_div_iff₀ (by positivity) (den_pos z)]
  unfold den
  linarith

theorem df_bound {z : ℝ} (hz : 0 ≤ z) : |df z| ≤ 1 := by
  rw [df, abs_div, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 3*(z^2 + 12*z + 18)),
    abs_of_pos (pow_pos (den_pos z) 2), div_le_iff₀ (pow_pos (den_pos z) 2)]
  have hh : 18 ≤ den z := by unfold den; nlinarith
  have hu : 3*(z^2 + 12*z + 18) ≤ 6 * den z := by unfold den; nlinarith
  nlinarith

theorem ddf_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ ddf z := by unfold ddf den; positivity

theorem curvature {z : ℝ} (hz : 0 ≤ z) : 3*ddf z ≤ -z*df z := by
  have hp := den_pos z
  unfold ddf df
  field_simp
  unfold den
  nlinarith [show 0 ≤ z^5 + 18*z^4 + 102*z^3 + 216*z^2 by positivity]

theorem ddf_bound {z : ℝ} (hz : 0 ≤ z) : |ddf z| ≤ 1 := by
  rw [abs_of_nonneg (ddf_nonneg hz)]
  have hu : -z * df z ≤ 3 := by
    have hp := den_pos z
    unfold df
    field_simp
    unfold den
    nlinarith [show 0 ≤ z^4 + 11*z^3 + 60*z^2 + 198*z by positivity]
  linarith [curvature hz]

theorem drift {z c d : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1/2) (hz : c ≤ z) (hd : d ≤ 1) :
    z*df z + d*ddf z ≤ -(c/10)*f z := by
  have h0 := hc.trans hz
  have hh : f z ≤ (z+6)*(-df z) := by
    have hp := den_pos z
    unfold df f
    field_simp
    unfold den
    nlinarith
  have hn : 0 ≤ -df z := by unfold df den; rw [neg_div, neg_neg]; positivity
  have hu : 3*c*(z+6) ≤ 20*z := by nlinarith [mul_le_mul_of_nonneg_right hc' h0]
  have hl := mul_le_mul_of_nonneg_right hu hn
  linarith [curvature h0, mul_le_mul_of_nonneg_left hh hc,
    mul_le_of_le_one_left (ddf_nonneg h0) hd]

theorem terminal {z X : ℝ} (hz : 1 ≤ z) (hX : 0 ≤ X) :
    exp (-X) ≤ (1 + |X - 4*z|) / z := by
  rw [le_div_iff₀ (by linarith : 0 < z)]
  rcases le_total X z with h | h
  · have ht := exp_le_one_iff.mpr (neg_nonpos.mpr hX)
    linarith [mul_le_of_le_one_left (show 0 ≤ z by linarith) ht, neg_le_abs (X - 4*z)]
  · rw [exp_neg, inv_mul_le_iff₀ (exp_pos X)]
    nlinarith [add_one_le_exp X, mul_nonneg (exp_pos X).le (abs_nonneg (X-4*z))]

end
end PowerTilt
