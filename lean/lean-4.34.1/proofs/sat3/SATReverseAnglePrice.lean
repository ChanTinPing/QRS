module

public import SATReversePathCharge
@[expose] public section

noncomputable section
open scoped Topology
open Set MeasureTheory Real
namespace Response.SATModel.ReverseReport

theorem angleField_mem_Ioo {t : ℝ} (ht : t∈Ioo 0 (Real.pi/2)) :
    angleField t∈Ioo 0 1 := by
  have hs := Real.sin_pos_of_pos_of_lt_pi ht.1
    (ht.2.trans (by linarith only [Real.pi_pos]))
  have hc := Real.cos_pos_of_mem_Ioo (x:=t) ⟨by linarith only [Real.pi_pos,ht.1],ht.2⟩
  have h := Real.sin_sq_add_cos_sq t
  exact ⟨sq_pos_of_pos hs,by unfold angleField; nlinarith only [h,sq_pos_of_pos hc]⟩

theorem angle_scalar_price {η t B : ℝ} (hB : 0≤B)
    (ht : t∈Ioo 0 (Real.pi/2)) {charge : ℝ}
    (h : charge≤B*twoEndFee η (angleField t)) :
    (angleVelocity t)^2/4*(max 1 η⁻¹)*charge ≤ (max 1 η⁻¹)*(max 1 η)*B := by
  let x := angleField t
  let A := max 1 η⁻¹
  let C := max 1 η
  have hx := angleField_mem_Ioo ht
  have hA : 0≤A := zero_le_one.trans (le_max_left _ _)
  have hx1 : 0≤1-x := sub_nonneg.mpr hx.2.le
  have hMix : x+η*(1-x)≤C := calc
    _ ≤ C*x+C*(1-x) := add_le_add
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) η) hx.1.le)
      (mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) η) hx1)
    _ = C := by ring
  calc
    _ ≤ ((angleVelocity t)^2/4*A)*(B*twoEndFee η x) :=
      mul_le_mul_of_nonneg_left h (mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) hA)
    _ = A*B/4*((angleVelocity t)^2*twoEndFee η x) := by ring
    _ = A*B*(x+η*(1-x)) := by
      rw [angle_input_charge η t hx]
      ring
    _ ≤ A*B*C := mul_le_mul_of_nonneg_left hMix (mul_nonneg hA hB)
    _ = _ := by ring

#print axioms angle_scalar_price
end Response.SATModel.ReverseReport

