module

public import SATTaggedRational
@[expose] public section

/-!
# Eliminate a continuous mark by depressing one cubic

On u≤1/3 the square-root parameter is relaxed to an arbitrary
nonnegative number; on u≥1/3 the extreme point is the right endpoint.
-/
noncomputable section
namespace Response.SATSign.Tagged
open Set

def discr (u b : ℝ) := b^3 + (-16*u^2+20*u-3)*(1-u)*b^2 +
  (-8*u^2+5*u+3)*(1-u)^2*b-(1-u)^5

theorem depressed {x q z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hd : 4*q^3 ≤ z^2) :
    0 ≤ x^3-3*q*x+z := by
  by_contra! ht
  have h1 : x^3+z < 3*q*x := by linarith only [ht]
  have h2 := mul_nonneg (sq_nonneg (2*x^3-z)) (show 0 ≤ x^3+4*z by positivity)
  have h3 := mul_le_mul_of_nonneg_right hd (pow_nonneg hx 3)
  have h4 := pow_lt_pow_left₀ h1 (by positivity) (show (3:ℕ) ≠ 0 by decide)
  linarith only [h2,h3,h4]

theorem low_cross {u b s : ℝ} (hu : 0 < u) (hu' : u ≤ 1/3)
    (hb : 0 < b) (hs : 0 ≤ s) (hd : 0 ≤ discr u b) :
    u*(1-u)*((1-u)*s-u) ≤ b*(u+(1-u)*s)*(u+(1-u)*s^2) := by
  let v := 1-u
  let a := b*u
  let c := v*(b-v)
  let d := v*(b+v)
  let q := a^2-3*a*c
  let z := 2*a^3-9*a*a*c+27*a^2*d
  have hv : 0 < v := by unfold v;linarith
  have ha : 0 < a := by unfold a;positivity
  have hz : 0 ≤ z := by
    rw [show z=2*a^2*(b*(1+8*v)+18*v^2) by unfold z c d a v; ring]
    positivity
  have he : 4*q^3 ≤ z^2 := by
    rw [← sub_nonneg,show z^2-4*q^3=108*a^3*v*discr u b by unfold z q c d a v discr; ring]
    positivity
  let t := v*s/u
  have ht : 0 ≤ t := by unfold t;positivity
  have h := depressed (q:=q) (show 0 ≤ 3*a*t+a by positivity) hz he
  have hm : 0 ≤ a*t^3+a*t^2+c*t+d := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 27*a^2 by positivity)
    unfold z q at h
    linarith only [h]
  have H := mul_nonneg (div_nonneg (sq_nonneg u) hv.le) hm
  apply sub_nonneg.mp
  refine le_trans H (le_of_eq ?_)
  unfold t a c d v
  have hv' : 0 < 1-u := hv
  field_simp
  ring

theorem endpoint_cross {u b s : ℝ} (hu : 1/3 ≤ u) (hu' : u ≤ 1/2)
    (hs : s ∈ Icc (0:ℝ) 1) (hb : u*(1-u)*(1-2*u) ≤ b) :
    u*(1-u)*((1-u)*s-u) ≤ b*(u+(1-u)*s)*(u+(1-u)*s^2) := by
  have hu0 : 0 ≤ u := by linarith
  have hv : 0 ≤ 1-u := by linarith
  have hs0 := hs.1
  have hs1 := sub_nonneg.2 hs.2
  have hc := mul_nonneg (mul_nonneg hv hs1) (mul_nonneg hv
    (sub_nonneg.mpr (pow_le_one₀ hs.1 hs.2 (n:=2))))
  have hD : 1-3*(1-u)*(1-s) ≤ (u+(1-u)*s)*(u+(1-u)*s^2) := by
    linarith only [hc,mul_nonneg hv (sq_nonneg (1-s))]
  have h1 := mul_le_mul_of_nonneg_left hD (by linarith : 0 ≤ 1-2*u)
  have h2 := mul_nonneg (show 0 ≤ 6*u-2 by linarith) (mul_nonneg hv hs1)
  have h3 : (1-u)*s-u ≤ (1-2*u)*((u+(1-u)*s)*(u+(1-u)*s^2)) := by
    linarith only [h1,h2]
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hu0 hv)
  have h5 := mul_le_mul_of_nonneg_right hb (show 0 ≤ (u+(1-u)*s)*(u+(1-u)*s^2) by positivity)
  linarith only [h4,h5]

#print axioms low_cross
#print axioms endpoint_cross
end Response.SATSign.Tagged
