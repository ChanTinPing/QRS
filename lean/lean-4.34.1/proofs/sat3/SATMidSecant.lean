module

public import SATMidMix
@[expose] public section

/-! Dividing by the off-diagonal displacement produces exactly the
product of two posterior derivatives and one prior derivative. -/

noncomputable section
namespace Response.SATSign.Middle

def slope (e : Bool) (q : Place) (p : Param) :=
  scaleNum e q / divisor q p ^ 2

theorem scaleNum_nn (e : Bool) (q : Place) : 0 ≤ scaleNum e q := by
  have h₂ := sub_nonneg.mpr q.2.property.2.le
  cases e
  · exact mul_nonneg q.2.property.1 h₂
  · exact mul_nonneg (sub_nonneg.mpr q.1.property.2.le) h₂

theorem slope_nn (e : Bool) (q : Place) (p : Param) : 0 ≤ slope e q p :=
  div_nonneg (scaleNum_nn _ _) (sq_nonneg _)

theorem amount_nn (e : Bool) (q r : Place) : 0 ≤ amount e q r :=
  div_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg (divisor_pos _ _).le _) (divisor_pos _ _).le)

theorem amount_axis (e : Bool) (q : Place) (p : Param) :
    amount e q (p,p) = slope e q p ^ 2 := by
  simp only [amount,slope,div_pow,← pow_mul]
  rw [← pow_succ]

def delta (r : Place) := |r.2.val-r.1.val|

theorem delta_damp (b : Factor) (r : Place) :
    delta (damp b r) = b.val * delta r := by
  simp only [delta,damp,shrink,← mul_sub,abs_mul,abs_of_nonneg b.property.1]

theorem delta_shift (e : Bool) (q r : Place) :
    delta (shifted e q r) =
      scaleNum e q / (divisor q r.2 * divisor q r.1) * delta r := by
  have h₂ := divisor_pos q r.2
  have h₁ := divisor_pos q r.1
  have hu : (move e q r.2).val - (move e q r.1).val =
      (linearNum e q + baseNum e q * q.2.val)/(divisor q r.2*divisor q r.1) *
        (r.2.val-r.1.val) := by
    change numerator e q r.2 / divisor q r.2 - numerator e q r.1 / divisor q r.1 = _
    field_simp
    unfold numerator divisor
    ring
  have hh : |linearNum e q + baseNum e q * q.2.val| = scaleNum e q := by
    cases e
    · rw [show linearNum false q + baseNum false q * q.2.val = -scaleNum false q by
        simp [linearNum,baseNum,scaleNum]; ring,abs_neg,abs_of_nonneg (scaleNum_nn _ _)]
    · rw [show linearNum true q + baseNum true q * q.2.val = scaleNum true q by
        simp [linearNum,baseNum,scaleNum]; ring,abs_of_nonneg (scaleNum_nn _ _)]
  simp only [delta,shifted,hu,abs_mul,abs_div,hh,abs_of_pos h₂,abs_of_pos h₁]

theorem secant (e : Bool) (q r : Place) :
    amount e q r * delta (shifted e q r) =
      slope e q r.2 ^ 2 * slope e q r.1 * delta r := by
  rw [delta_shift]
  simp only [amount,slope,div_eq_mul_inv,mul_inv_rev,← inv_pow]
  ring

def cube (x : ℝ) : ℝ := x ^ ((3:ℕ)⁻¹ : ℝ)

theorem cube_pow {x : ℝ} (hx : 0 ≤ x) : cube x ^ 3 = x :=
  Real.rpow_inv_natCast_pow hx (by decide : (3:ℕ) ≠ 0)

theorem cube_ge {x : ℝ} (hx : 1 ≤ x) : 1 ≤ cube x :=
  Real.one_le_rpow hx (by positivity)

theorem young {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u^2*v ≤ (2/3)*u^3+(1/3)*v^3 := by
  nlinarith only [mul_nonneg (show 0 ≤ 2*u+v by positivity) (sq_nonneg (u-v))]

theorem split_bound {a b r s A B : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 1 ≤ r) (hs : 1 ≤ s) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    a^2*b*(cube r ^ 2 * cube s) ≤
      (cube A ^ 2 * cube B) * ((2/3)*(a^3*r/A)+(1/3)*(b^3*s/B)) := by
  have h₁ := zero_lt_one.trans_le (cube_ge hA)
  have h₂ := zero_lt_one.trans_le (cube_ge hB)
  have h₃ := zero_lt_one.trans_le (cube_ge hr)
  have h₄ := zero_lt_one.trans_le (cube_ge hs)
  have h := mul_le_mul_of_nonneg_left (young (u := a*cube r/cube A) (v := b*cube s/cube B)
    (by positivity) (by positivity)) (show 0 ≤ cube A ^ 2 * cube B by positivity)
  rw [div_pow _ _ 3,div_pow _ _ 3,mul_pow _ _ 3,mul_pow _ _ 3,
    cube_pow (zero_le_one.trans hr),cube_pow (zero_le_one.trans hs),
    cube_pow (zero_le_one.trans hA),cube_pow (zero_le_one.trans hB)] at h
  exact le_trans (le_of_eq (by field_simp)) h

end Response.SATSign.Middle
