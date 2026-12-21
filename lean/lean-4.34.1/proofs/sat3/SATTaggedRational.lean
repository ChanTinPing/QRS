module

public import Response.SATSign.FaceHighAverage
@[expose] public section

/-! Two omitted marks: reduce the exact rational curvature to one
bivariate polynomial test on the unit square. -/
noncomputable section
namespace Response.SATSign.Tagged
open MeasureTheory Set
open Response.SAT
open Response.ER (UnitInterval Law)
set_option maxHeartbeats 900000

def Majorant (B : ℝ → ℝ) : Prop :=
  ∀ u ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1,
    u*(1-u)*((1-u)*s-u) ≤ B u*(u+(1-u)*s)*(u+(1-u)*s^2)

theorem cross_identity {u y z : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (hy : 0 ≤ y) (hz : 0 ≤ z) :
    let v := 1-u
    u/(u+v*(y*z))-u/(u+v*y)-(u/(u+v*z)-u) =
      (1-z)*(1-y)*(u*v*(v^2*(y*z)-u^2))/((u+v*y)*(u+v*z)*(u+v*(y*z))) := by
  have hv := sub_nonneg.2 hu'
  dsimp
  field_simp
  ring

theorem cross_le {B : ℝ → ℝ} (HB : Majorant B)
    {u y z : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (hB : 0 ≤ B u)
    (hy : y ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) :
    let v := 1-u
    u/(u+v*(y*z))-u/(u+v*y)-(u/(u+v*z)-u) ≤ B u*(1-z)*(1-y) := by
  let v := 1-u
  let s := Real.sqrt (y*z)
  have hv : 0 ≤ v := sub_nonneg.2 hu'
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s^2 = y*z := Real.sq_sqrt (mul_nonneg hy.1 hz.1)
  have hupp : y*z ≤ 1 := (mul_le_of_le_one_right hy.1 hz.2).trans hy.2
  have hs1 : s ≤ 1 := by nlinarith only [hsq,hupp]
  have ham : 2*s ≤ y+z := by
    nlinarith only [hs,hy.1,hz.1,hsq,sq_nonneg (y-z)]
  have hd : (u+v*s)^2 ≤ (u+v*y)*(u+v*z) := by
    have h := mul_le_mul_of_nonneg_left ham (mul_nonneg hu.le hv)
    rw [show (u+v*s)^2 = u^2+u*v*(2*s)+v^2*s^2 by ring,hsq]
    linarith only [h]
  have hc : u*v*(v^2*(y*z)-u^2) ≤ B u*((u+v*y)*(u+v*z)*(u+v*(y*z))) := by
    rw [← hsq]
    have ht := mul_le_mul_of_nonneg_right (HB u ⟨hu.le,hu'⟩ s ⟨hs,hs1⟩)
      (show 0 ≤ u+v*s by positivity)
    refine le_trans (b:=B u*((u+v*s)^2*(u+v*s^2))) ?_
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (by positivity)) hB)
    dsimp [v] at ht ⊢
    linarith only [ht]
  have hy0 := hy.1
  have hz0 := hz.1
  have hD : 0 < (u+v*y)*(u+v*z)*(u+v*(y*z)) := by positivity
  have he := cross_identity hu hu' hy.1 hz.1
  dsimp only at he ⊢
  rw [he]
  apply (div_le_iff₀ hD).mpr
  have h := mul_le_mul_of_nonneg_left hc (mul_nonneg (sub_nonneg.2 hz.2) (sub_nonneg.2 hy.2))
  dsimp [v] at h ⊢
  linarith only [h]

theorem norm_read {b a : UnitInterval} (hb : 0 < b.val) (x : UnitInterval) :
    let u := highOppRead b a
    highOppRead b (mult a x) = u/(u+(1-u)*x.val) := by
  have ha := a.property.1
  have hx := x.property.1
  have hb' := sub_nonneg.2 b.property.2
  have hu : 0 < highOppRead b a := div_pos hb (add_pos_of_pos_of_nonneg hb (mul_nonneg ha hb'))
  have hu' := sub_nonneg.2 (highOppRead_le_one b a)
  have he : 0 < highOppRead b a + (1-highOppRead b a)*x.val := by positivity
  dsimp only
  rw [eq_div_iff he.ne']
  unfold highOppRead
  simp only [mult]
  field_simp
  ring

theorem mark_second {B : ℝ → ℝ} (HB : Majorant B) (hn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ B t)
    (hm : AntitoneOn B (Icc (0:ℝ) 1)) (b x y z : UnitInterval) :
    highOppRead b (mult (mult x y) z) - highOppRead b (mult x y) -
      (highOppRead b (mult x z) - highOppRead b x) ≤ B b.val*(1-z.val)*(1-y.val) := by
  have he := mul_nonneg (sub_nonneg.2 z.property.2) (sub_nonneg.2 y.property.2)
  by_cases hb : b.val = 0
  · have hd := mul_nonneg (hn b.val b.property) he
    simp only [highOppRead,hb,zero_div,sub_self,mul_assoc] at hd ⊢
    exact hd
  have hb' : 0 < b.val := lt_of_le_of_ne b.property.1 (Ne.symm hb)
  let u := highOppRead b x
  have hu : 0 < u := div_pos hb' (add_pos_of_pos_of_nonneg hb'
    (mul_nonneg x.property.1 (sub_nonneg.2 b.property.2)))
  have hu' : u ≤ 1 := highOppRead_le_one b x
  have hbu : b.val ≤ u := by
    have h := highOppRead_antitone b (show x ≤ fullValue from x.property.2)
    have hi : highOppRead b fullValue = b.val := by
      unfold highOppRead
      rw [show b.val+fullValue.val*(1-b.val)=1 by unfold fullValue; dsimp; ring,div_one]
    exact hi.symm.le.trans h
  have hh : mult (mult x y) z = mult x (mult y z) := by
    apply Subtype.ext
    exact mul_assoc _ _ _
  rw [hh,norm_read hb' (mult y z),norm_read hb' y,norm_read hb' z]
  refine (cross_le HB hu hu' (hn u ⟨hu.le,hu'⟩) y.property z.property).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (hm b.property ⟨hu.le,hu'⟩ hbu) (sub_nonneg.2 z.property.2)) (sub_nonneg.2 y.property.2)

#print axioms mark_second
end Response.SATSign.Tagged
