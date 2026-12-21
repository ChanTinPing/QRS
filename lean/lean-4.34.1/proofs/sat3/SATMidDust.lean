module

public import SATMidDustPolynomials
public import SATSelectedNearReveal
@[expose] public section

/-! A scalar majorant of the moving price. The multiplier on the small
survival branch vanishes in the calibrated expectation. -/

noncomputable section
namespace Response.SATSign.MidDust
open MeasureTheory Real
open Response.SAT
open Response.ER (UnitInterval)
set_option maxHeartbeats 2000000

def slope (x : ℝ) : ℝ := 1/2-x/(1+x)-1.4*x^2*(1-x^2)

def mark (v : UnitInterval) : ℝ :=
  if √v.val ≤ 0.41 then slope (√v.val)/v.val else 0

theorem mark_meas : Measurable mark := by
  unfold mark slope
  refine Measurable.ite (measurableSet_le (by fun_prop) measurable_const) ?_ measurable_const
  fun_prop

theorem mark_abs (v : UnitInterval) : |mark v| ≤ 4*invValue v := by
  let x := √v.val
  have hx : 0 ≤ x := sqrt_nonneg _
  have he : x^2 = v.val := sq_sqrt v.property.1
  have hu := v.property.2
  unfold mark
  split
  · rw [abs_div,abs_of_nonneg v.property.1,div_eq_mul_inv]
    have hr : x/(1+x) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have ht : 0 ≤ x/(1+x) := by positivity
    have hm : 0 ≤ 1.4*x^2*(1-x^2) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (he.le.trans hu))
    have hs : |slope x| ≤ 4 := by
      unfold slope
      rw [abs_le]
      constructor <;> linarith only [ht,hr,hm,he,hu,sq_nonneg (x^2)]
    exact mul_le_mul_of_nonneg_right hs (invValue_nonneg v)
  rw [abs_zero]
  exact mul_nonneg (by norm_num) (invValue_nonneg v)

private theorem dust_small {x y : ℝ} (hx : 0 < x) (hu : x ≤ 0.41)
    (hy : 0 ≤ y) (hv : y ≤ 1) :
    (y-y^2)/x ≤ (1-y^2)*(1.4*y^2+bill (1-x^2))+(y^2-x^2)*(slope x/x^2) := by
  have h₁ : 1/(1+x)-1.4*x^2 ≤ bill (1-x^2) := by
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    linarith only [small hx.le hu]
  have h₂ : 0 ≤ 1/2-1.4*x^2*(y+x)^2 := by
    have h := mul_le_mul (pow_le_pow_left₀ hx.le hu 2)
      (pow_le_pow_left₀ (add_nonneg hy hx.le) (add_le_add hv hu) 2)
      (sq_nonneg _) (sq_nonneg _)
    linarith only [h]
  have h₃ : 0 ≤ 1-y^2 := by nlinarith
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left
    (add_le_add_right h₁ (1.4*y^2)) h₃) _)
  rw [← sub_nonneg]
  have he : (1-y^2)*(1.4*y^2+(1/(1+x)-1.4*x^2))+(y^2-x^2)*(slope x/x^2)-(y-y^2)/x =
      (y-x)^2*(1/2-1.4*x^2*(y+x)^2)/x^2 := by
    unfold slope
    field_simp
    ring
  rw [he]
  positivity

private theorem dust_large {x y : ℝ} (hx : 0.41 < x) (hu : x^2 ≤ 1)
    (hy : 0 ≤ y) (hv : y ≤ 1) :
    (y-y^2)/x ≤ (1-y^2)*(1.4*y^2+bill (1-x^2)) := by
  let z := 1-x^2
  let u := trial z
  let f := y/(1+y)
  have hx₀ : 0 < x := by linarith
  have hz : 0 ≤ z := sub_nonneg.mpr hu
  have hz' : z ≤ 0.8319 := by unfold z; nlinarith
  have h₁ := large hz hz'
  have hu₀ : 0 ≤ u := trial_nonneg hz
  have h₂ : 0 ≤ y^2+u^3-(1+u)^3*f^2 := by
    rw [show y^2+u^3-(1+u)^3*f^2 = (y-u)^2*(y^2+(2+2*u)*y+u)/(1+y)^2 by
      unfold f; field_simp; ring]
    positivity
  have h₃ : (y-y^2)/x = (1-y^2)*(f/x) := by unfold f; field_simp; ring
  rw [h₃]
  apply mul_le_mul_of_nonneg_left _ (by nlinarith)
  apply le_of_mul_le_mul_left _ (show 0 < 4*1.4*x^2*(1+u)^3 by positivity)
  rw [show 4*1.4*x^2*(1+u)^3*(f/x)=4*1.4*x*(1+u)^3*f by field_simp]
  rw [show 1-z=x^2 by unfold z; ring] at h₁
  change 0 ≤ 4*1.4*x^2*(1+u)^3*(bill (1-x^2)-1.4*u^3)-1 at h₁
  linarith only [h₁, mul_nonneg (show 0 ≤ 4*1.4^2*x^2*(1+u)^3 by positivity) h₂,
    sq_nonneg (2*1.4*x*(1+u)^3*f-1)]

theorem dust_bound (v : Input) (hpos : 0 < v.1.val) :
    Frame.dust v ≤ 1.4 * (v.2.val*(1-v.2.val)) +
      ((1-v.1.val) * bill (1-v.1.val)) +
      (v.2.val-v.1.val)*(mark v.1-bill (1-v.1.val)) := by
  let x := √v.1.val
  let y := √v.2.val
  have hx : 0 < x := sqrt_pos.mpr hpos
  have hy : 0 ≤ y := sqrt_nonneg _
  have he : x^2 = v.1.val := sq_sqrt v.1.property.1
  have he' : y^2 = v.2.val := sq_sqrt v.2.property.1
  have hu := he.le.trans v.1.property.2
  have hv : y ≤ 1 := by nlinarith only [he'.le.trans v.2.property.2]
  change (y-v.2.val)/x ≤ _
  unfold mark
  split
  · rename_i h
    rw [← he, ← he',Real.sqrt_sq hx.le]
    linarith only [dust_small hx h hy hv]
  rename_i h
  rw [← he, ← he']
  linarith only [dust_large (lt_of_not_ge h : 0.41 < x) hu hy hv]

end Response.SATSign.MidDust
