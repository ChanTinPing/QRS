module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Normed.Order.Lattice
@[expose] public section

/-! The deletion flow for a triple subtracts the *same* product
from each of its three coordinates. Its positive contribution to
L¹ distance is controlled entirely by rates at the reference
profile. The true profile needs only nonnegative coordinates. -/
namespace JSP960.TrueFourCycle

def triadicSide (b : Bool) : ℝ := if b then 1 else -1

theorem triadic_reference_only_L1
    (x y z X Y Z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
    (hX : 0≤X) (hY : 0≤Y) (hZ : 0≤Z)
    (a b c : Bool)
    (ha : 0≤triadicSide a*(x-X)) (hb : 0≤triadicSide b*(y-Y))
    (hc : 0≤triadicSide c*(z-Z)) :
    -(x*y*z-X*Y*Z)*(triadicSide a+triadicSide b+triadicSide c)≤
      (Y*Z)*|x-X|+(X*Z)*|y-Y|+(X*Y)*|z-Z| := by
  have hP {u v w U V W : ℝ} (hu : 0≤u) (hv : 0≤v) (hw : 0≤w)
      (hU : 0≤U) (hV : 0≤V) (ha : u≤U) (hb : v≤V) (hc : w≤W) :
      u*v*w≤U*V*W :=
    mul_le_mul (mul_le_mul ha hb hv hU) hc hw (mul_nonneg hU hV)
  have hA : 0≤(Y*Z)*|x-X| := mul_nonneg (mul_nonneg hY hZ) (abs_nonneg _)
  have hB : 0≤(X*Z)*|y-Y| := mul_nonneg (mul_nonneg hX hZ) (abs_nonneg _)
  have hC : 0≤(X*Y)*|z-Z| := mul_nonneg (mul_nonneg hX hY) (abs_nonneg _)
  cases a <;> cases b <;> cases c <;> norm_num [triadicSide] at ha hb hc ⊢
  · have hm : x*y*z≤X*Y*Z := hP hx hy hz hX hY
      (by linarith only [ha]) (by linarith only [hb]) (by linarith only [hc])
    linarith only [hm,hA,hB,hC]
  · have hm : x*y*z≤X*Y*z := hP hx hy hz hX hY
      (by linarith only [ha]) (by linarith only [hb]) le_rfl
    rw [abs_of_nonneg (show 0≤z-Z by linarith only [hc])]
    linarith only [hm,hA,hB]
  · have hm : x*y*z≤X*y*Z := hP hx hy hz hX hy
      (by linarith only [ha]) le_rfl (by linarith only [hc])
    rw [abs_of_nonneg (show 0≤y-Y by linarith only [hb])]
    linarith only [hm,hA,hC]
  · have hm : x*Y*Z≤x*y*z := hP hx hY hZ hx hy
      le_rfl (by linarith only [hb]) (by linarith only [hc])
    rw [abs_of_nonpos (show x-X≤0 by linarith only [ha])]
    linarith only [hm,hB,hC]
  · have hm : x*y*z≤x*Y*Z := hP hx hy hz hx hY
      le_rfl (by linarith only [hb]) (by linarith only [hc])
    rw [abs_of_nonneg (show 0≤x-X by linarith only [ha])]
    linarith only [hm,hB,hC]
  · have hm : X*y*Z≤x*y*z := hP hX hy hZ hx hy
      (by linarith only [ha]) le_rfl (by linarith only [hc])
    rw [abs_of_nonpos (show y-Y≤0 by linarith only [hb])]
    linarith only [hm,hA,hC]
  · have hm : X*Y*z≤x*y*z := hP hX hY hz hx hy
      (by linarith only [ha]) (by linarith only [hb]) le_rfl
    rw [abs_of_nonpos (show z-Z≤0 by linarith only [hc])]
    linarith only [hm,hA,hB]
  · have hm : X*Y*Z≤x*y*z := hP hX hY hZ hx hy
      (by linarith only [ha]) (by linarith only [hb]) (by linarith only [hc])
    linarith only [hm,hA,hB,hC]

end JSP960.TrueFourCycle
