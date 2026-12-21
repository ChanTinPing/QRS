module

public import Response.SATSign.FaceHighStationary
public import Response.SAT.Four
public import Response.SATModel.Boundary
public import Response.SATModel.Hull
@[expose] public section

/-! Direct bounds for the first price and second moment at a selected
stationary channel. The Eighth-order inequality is just a pointwise tangent
to x⁸ as a function of x², integrated with the same weight y(1-y). -/
noncomputable section
namespace Response.SATSign.Tagged
open MeasureTheory
open Response.SAT
open Response.SATModel.Boundary (rate rate_pos rate_mem in_box)
open Response.SATModel.Field (hi upper)
open Response.SATModel.Field.Mesh (anchors)
local notation "P" => Response.SATModel.Boundary.prior

theorem speed : rate ≤ 6.40018 :=
  rate_mem.2.trans (by norm_num [hi,upper])

theorem site₁ : Shape.prior P 1 ≤ 0.4292 := by
  have h : 10^10*Shape.prior P 1 ≤ ((4291995953 : ℕ):ℝ) := (anchors in_box 0).2
  norm_num at h
  linarith only [h]

theorem site₃ : 0.191821 ≤ Shape.prior P 3 ∧ Shape.prior P 3 ≤ 0.191824 := by
  have h : ((1918211014:ℕ):ℝ) ≤ 10^10*Shape.prior P 3 ∧
      10^10*Shape.prior P 3 ≤ ((1918231269:ℕ):ℝ) := anchors in_box 2
  norm_num at h
  constructor <;> linarith only [h.1,h.2]

theorem site₉ : Shape.prior P 9-Shape.prior P 10 ≤ 0.007089 := by
  have hu : 10^10*Shape.prior P 9 ≤ ((660445728:ℕ):ℝ) := (anchors in_box 8).2
  have hl : ((589556762:ℕ):ℝ) ≤ 10^10*Shape.prior P 10 := (anchors in_box 9).1
  norm_num at hu hl
  linarith only [hu,hl]

theorem gap_eighth (Γ : ChannelLaw) :
    32*(mixed Γ 1 2-mixed Γ 2 2) ≤
      27*(mixed Γ 1 8-mixed Γ 2 8)+16*(mixed Γ 1 0-mixed Γ 2 0) := by
  have hd (k : ℕ) : mixed Γ 1 k-mixed Γ 2 k =
      ∫ x:Input, (x.2.val*(1-x.2.val))*x.1.val^k ∂Γ.toMeasure := by
    rw [mixed,mixed,← integral_sub (Shape.integrable Γ 1 k) (Shape.integrable Γ 2 k)]
    apply integral_congr_ae
    filter_upwards [] with x
    unfold mono
    ring
  rw [hd,hd,hd,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add (compact_int (by fun_prop)) (compact_int (by fun_prop))]
  apply integral_mono (compact_int (by fun_prop)) (compact_int (by fun_prop))
  intro x
  have hy := mul_nonneg x.2.property.1 (sub_nonneg.mpr x.2.property.2)
  have hx : (0:ℝ) ≤ x.1.val^4 + 4/3*x.1.val^2 + 4/3 := by positivity
  dsimp only
  linarith only [mul_nonneg hy (mul_nonneg (sq_nonneg (x.1.val^2-2/3)) hx)]

theorem price₂ {Γ : ChannelLaw} (hc : Calibrated P Γ) (hM : 0.393 ≤ mixed Γ 2 0) :
    highBlueR rate Γ 1 2 ≤ 0.056 := by
  have he := gap_eighth Γ
  rw [Shape.mean hc,Shape.mean hc,Shape.mean hc] at he
  have hj : Shape.prior P 10 ≤ mixed Γ 2 8 := Shape.jensen hc 8
  have hlo : 0.16773 ≤ mixed Γ 2 2 := by
    norm_num at he
    linarith only [he,hj,hM,site₁,site₃.1,site₉]
  rw [highBlueR_mixed,Shape.mean hc]
  have H : (Shape.prior P 3)^2-(mixed Γ 2 2)^2 ≤ (0.191824:ℝ)^2-0.16773^2 :=
    sub_le_sub (pow_le_pow_left₀ (le_trans (by norm_num) site₃.1) site₃.2 2)
      (pow_le_pow_left₀ (by norm_num) hlo 2)
  exact (mul_le_mul_of_nonneg_left H rate_pos.le).trans
    ((mul_le_mul_of_nonneg_right speed (by norm_num : (0:ℝ) ≤ 0.191824^2-0.16773^2)).trans
      (by norm_num))

theorem slope_third (Γ : ChannelLaw) :
    1.83*mixed Γ 2 0-0.915^2*mixed Γ 1 0 ≤ mixed Γ 3 0 := by
  rw [mixed,mixed,mixed,← integral_const_mul,← integral_const_mul,
    ← integral_sub ((Shape.integrable Γ 2 0).const_mul _) ((Shape.integrable Γ 1 0).const_mul _)]
  apply integral_mono (((Shape.integrable Γ 2 0).const_mul _).sub
    ((Shape.integrable Γ 1 0).const_mul _)) (Shape.integrable Γ 3 0)
  intro x
  simp only [Pi.sub_apply,mono,pow_zero,mul_one,pow_one]
  linarith only [mul_nonneg x.2.property.1 (sq_nonneg (x.2.val-0.915))]

theorem rate₂ {Γ : ChannelLaw} (hc : Calibrated P Γ) (hM : 0.393 ≤ mixed Γ 2 0) :
    highBlueR rate Γ 2 0 ≤ 0.160 := by
  have h := slope_third Γ
  rw [Shape.mean hc] at h
  have hs : (0:ℝ) ≤ 1.83*mixed Γ 2 0-0.915^2*0.4292 := by linarith only [hM]
  have hj := pow_le_pow_left₀ hs
    (show 1.83*mixed Γ 2 0-0.915^2*0.4292 ≤ mixed Γ 3 0 by linarith only [h,site₁]) 2
  have hm : (mixed Γ 2 0)^2-(mixed Γ 3 0)^2 ≤ 0.02496 := by
    linarith only [hj,sq_nonneg (mixed Γ 2 0-0.393),hM]
  rw [highBlueR_mixed]
  exact (mul_le_mul_of_nonneg_left hm rate_pos.le).trans
    ((mul_le_mul_of_nonneg_right speed (by norm_num : (0:ℝ) ≤ 0.02496)).trans (by norm_num))

#print axioms price₂
#print axioms rate₂
end Response.SATSign.Tagged
