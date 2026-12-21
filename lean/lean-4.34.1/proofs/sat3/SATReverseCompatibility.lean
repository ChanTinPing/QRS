module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
@[expose] public section

namespace Response.SATModel.ReverseReport

/-- The untouched compatibility price of a legal directed warning socket. -/
noncomputable def compat (x y : ℝ) : ℝ := (1 - x * y)⁻¹

theorem den_lower {x y δ : ℝ} (hx : 0 ≤ x) (hxδ : x ≤ 1 - δ) (hy : y ≤ 1) :
    δ ≤ 1 - x * y := by
  have h := mul_le_mul_of_nonneg_left hy hx
  linarith

theorem den_pos {x y δ : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) (hxδ : x ≤ 1 - δ)
    (hy : y ≤ 1) : 0 < 1 - x * y :=
  hδ.trans_le (den_lower hx hxδ hy)

theorem compat_bounds {x y δ : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) (hxδ : x ≤ 1 - δ)
    (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    1 ≤ compat x y ∧ compat x y ≤ δ⁻¹ := by
  have hp := den_pos hδ hx hxδ hy1
  unfold compat
  exact ⟨(one_le_inv₀ hp).2 (by linarith only [mul_nonneg hx hy]),
    (inv_le_inv₀ hp hδ).2 (den_lower hx hxδ hy1)⟩

theorem compat_change_right {x y z : ℝ} (hy : 1 - x*y ≠ 0) (hz : 1 - x*z ≠ 0) :
    compat x y - compat x z = x*(y-z)*(compat x y*compat x z) := by
  unfold compat
  field_simp [hy,hz]
  ring

theorem compat_change_left {x t y : ℝ} (hx : 1 - x*y ≠ 0) (ht : 1 - t*y ≠ 0) :
    compat x y - compat t y = (x-t)*y*(compat x y*compat t y) := by
  unfold compat
  have ht' : 1-y*t ≠ 0 := by simpa only [mul_comm y t] using ht
  field_simp [hx,ht,ht']
  ring

theorem compat_rectangle {x t y z : ℝ}
    (hxy : 1-x*y ≠ 0) (hxz : 1-x*z ≠ 0) (hty : 1-t*y ≠ 0) (htz : 1-t*z ≠ 0) :
    (compat x y - compat x z) - (compat t y - compat t z) =
      (x-t)*(y-z)*(1-x*t*y*z)*(compat x y*compat x z*compat t y*compat t z) := by
  unfold compat
  have hty' : 1-y*t ≠ 0 := by simpa only [mul_comm y t] using hty
  have htz' : 1-z*t ≠ 0 := by simpa only [mul_comm z t] using htz
  field_simp [hxy,hxz,hty,htz,hty',htz']
  ring

theorem compat_change_right_le {x y z δ : ℝ}
    (hδ : 0 < δ) (hx : 0 ≤ x) (hxδ : x ≤ 1 - δ)
    (hy : 0 ≤ y) (hy1 : y ≤ 1) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    |compat x y - compat x z| ≤ δ⁻¹ ^ 2 * |y-z| := by
  have hxy := compat_bounds hδ hx hxδ hy hy1
  have hxyup := hxy.2
  have hxynn : (0:ℝ) ≤ _ := (show (0:ℝ) ≤ 1 by norm_num).trans hxy.1
  have hxz := compat_bounds hδ hx hxδ hz hz1
  have hxzup := hxz.2
  have hxznn : (0:ℝ) ≤ _ := (show (0:ℝ) ≤ 1 by norm_num).trans hxz.1
  have hx1 : x ≤ 1 := by linarith
  have hp : 0 ≤ compat x y * compat x z := by
    exact mul_nonneg ((show (0:ℝ) ≤ 1 by norm_num).trans hxy.1) ((show (0:ℝ) ≤ 1 by norm_num).trans hxz.1)
  rw [compat_change_right (den_pos hδ hx hxδ hy1).ne' (den_pos hδ hx hxδ hz1).ne',
    abs_mul,abs_mul,abs_of_nonneg hx,abs_of_nonneg hp]
  calc
    x * |y-z| * (compat x y * compat x z) ≤ 1 * |y-z| * (δ⁻¹ * δ⁻¹) := by
      gcongr
    _ = δ⁻¹ ^ 2 * |y-z| := by ring

theorem compat_change_left_le {x t y δ : ℝ}
    (hδ : 0 < δ) (hx : 0 ≤ x) (hxδ : x ≤ 1 - δ)
    (ht : 0 ≤ t) (htδ : t ≤ 1 - δ) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    |compat x y - compat t y| ≤ δ⁻¹ ^ 2 * |x-t| := by
  have hxy := compat_bounds hδ hx hxδ hy hy1
  have hxyup := hxy.2
  have hxynn : (0:ℝ) ≤ _ := (show (0:ℝ) ≤ 1 by norm_num).trans hxy.1
  have hty := compat_bounds hδ ht htδ hy hy1
  have htyup := hty.2
  have htynn : (0:ℝ) ≤ _ := (show (0:ℝ) ≤ 1 by norm_num).trans hty.1
  have hp : 0 ≤ compat x y * compat t y := by
    exact mul_nonneg ((show (0:ℝ) ≤ 1 by norm_num).trans hxy.1) ((show (0:ℝ) ≤ 1 by norm_num).trans hty.1)
  rw [compat_change_left (den_pos hδ hx hxδ hy1).ne' (den_pos hδ ht htδ hy1).ne',
    abs_mul,abs_mul,abs_of_nonneg hy,abs_of_nonneg hp]
  calc
    |x-t| * y * (compat x y * compat t y) ≤ |x-t| * 1 * (δ⁻¹ * δ⁻¹) := by
      gcongr
    _ = δ⁻¹ ^ 2 * |x-t| := by ring

theorem compat_rectangle_le {x t y z δ : ℝ}
    (hδ : 0 < δ) (hx : 0 ≤ x) (hxδ : x ≤ 1 - δ)
    (ht : 0 ≤ t) (htδ : t ≤ 1 - δ)
    (hy : 0 ≤ y) (hy1 : y ≤ 1) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    |(compat x y - compat x z) - (compat t y - compat t z)| ≤
      δ⁻¹ ^ 4 * |x-t| * |y-z| := by
  have hxy := compat_bounds hδ hx hxδ hy hy1
  have hxyup := hxy.2
  have hxynn : (0:ℝ) ≤ _ := (show (0:ℝ) ≤ 1 by norm_num).trans hxy.1
  have hxz := compat_bounds hδ hx hxδ hz hz1
  have hxzup := hxz.2
  have hxznn : (0:ℝ) ≤ _ := (show (0:ℝ) ≤ 1 by norm_num).trans hxz.1
  have hty := compat_bounds hδ ht htδ hy hy1
  have htyup := hty.2
  have htynn : (0:ℝ) ≤ _ := (show (0:ℝ) ≤ 1 by norm_num).trans hty.1
  have htz := compat_bounds hδ ht htδ hz hz1
  have htzup := htz.2
  have htznn : (0:ℝ) ≤ _ := (show (0:ℝ) ≤ 1 by norm_num).trans htz.1
  have hx1 : x ≤ 1 := by linarith
  have ht1 : t ≤ 1 := by linarith
  have hp0 : 0 ≤ x*t*y*z := by positivity
  have hp1 : x*t*y*z ≤ 1*1*1*1 := by gcongr
  have hn : 0 ≤ 1-x*t*y*z := by linarith
  have htop : 1-x*t*y*z ≤ 1 := by linarith
  have hp : 0 ≤ compat x y*compat x z*compat t y*compat t z := by
    exact mul_nonneg (mul_nonneg (mul_nonneg ((show (0:ℝ) ≤ 1 by norm_num).trans hxy.1) ((show (0:ℝ) ≤ 1 by norm_num).trans hxz.1))
      ((show (0:ℝ) ≤ 1 by norm_num).trans hty.1)) ((show (0:ℝ) ≤ 1 by norm_num).trans htz.1)
  rw [compat_rectangle (den_pos hδ hx hxδ hy1).ne' (den_pos hδ hx hxδ hz1).ne'
    (den_pos hδ ht htδ hy1).ne' (den_pos hδ ht htδ hz1).ne',
    abs_mul,abs_mul,abs_mul,abs_of_nonneg hn,abs_of_nonneg hp]
  calc
    |x-t| * |y-z| * (1-x*t*y*z)*(compat x y*compat x z*compat t y*compat t z) ≤
      |x-t| * |y-z| * 1*(δ⁻¹*δ⁻¹*δ⁻¹*δ⁻¹) := by gcongr
    _ = δ⁻¹ ^ 4 * |x-t| * |y-z| := by ring

end Response.SATModel.ReverseReport

#print axioms Response.SATModel.ReverseReport.compat_rectangle_le
