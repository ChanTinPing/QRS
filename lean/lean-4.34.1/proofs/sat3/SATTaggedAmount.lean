module

public import SATTaggedSite
public import SATTaggedKernel
@[expose] public section

/-! Decreasing price sequences: θ and the apparent infinite convolution
cost are unnecessary once the first squared mark is bounded directly. -/
noncomputable section
namespace Response.SATSign.Tagged
open MeasureTheory Finset
open Response.SAT
open Response.SATModel.Boundary (rate rate_pos)
local notation "P" => Response.SATModel.Boundary.prior

def taggedAmount (d : ℝ) (Γ : ChannelLaw) (j : ℕ) : ℝ :=
  ∑ t ∈ range 25, (coeff (t+1):ℝ)/1000000000000 * highBlueR d Γ j (t+1)


theorem rate₁ {Γ : ChannelLaw} (hc : Calibrated P Γ) (hM : 0.393 ≤ mixed Γ 2 0) :
    highBlueR rate Γ 1 0 ≤ 0.1905 := by
  have hz : 0 ≤ Shape.prior P 1 := integral_nonneg fun x => pow_nonneg x.property.1 1
  rw [highBlueR_mixed,Shape.mean hc]
  have h : (Shape.prior P 1)^2-(mixed Γ 2 0)^2 ≤ (0.4292:ℝ)^2-0.393^2 :=
    sub_le_sub (pow_le_pow_left₀ hz site₁ 2) (pow_le_pow_left₀ (by norm_num) hM 2)
  exact (mul_le_mul_of_nonneg_left h rate_pos.le).trans
    ((mul_le_mul_of_nonneg_right speed (by norm_num : (0:ℝ) ≤ 0.4292^2-0.393^2)).trans
      (by norm_num))

theorem blue_anti (Γ : ChannelLaw) {j k t s : ℕ} (hj : j ≤ k) (ht : t ≤ s) :
    highBlueR rate Γ k s ≤ highBlueR rate Γ j t := by
  apply mul_le_mul_of_nonneg_left _ rate_pos.le
  apply integral_mono (compact_int (by fun_prop)) (compact_int (by fun_prop))
  intro u
  have hx := sub_nonneg.mpr u.1.property.2
  have hy := sub_nonneg.mpr u.2.property.2
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hy (sub_le_self _ u.2.property.1) hj) u.2.property.1)
    (pow_le_pow_of_le_one hx (sub_le_self _ u.1.property.1) ht)
    (pow_nonneg hx s) (mul_nonneg u.2.property.1 (pow_nonneg hy j))

theorem blue_linear (Γ : ChannelLaw) :
    highBlueR rate Γ 1 1 ≤ highBlueR rate Γ 1 2 + highBlueR rate Γ 1 0 / 4 := by
  unfold highBlueR
  rw [mul_div_assoc,← mul_add,← integral_div,← integral_add (compact_int (by fun_prop))
    (compact_int (by fun_prop))]
  refine mul_le_mul_of_nonneg_left (integral_mono (compact_int (by fun_prop))
    (compact_int (by fun_prop)) ?_) rate_pos.le
  intro u
  have h := mul_nonneg (mul_nonneg u.2.property.1 (sub_nonneg.mpr u.2.property.2))
    (sq_nonneg (1-u.1.val-1/2))
  simp only [pow_one,pow_zero,mul_one]
  linarith only [h]

set_option maxHeartbeats 1500000 in
theorem sum_coeff :
    (∑ t ∈ range 24, (coeff (t+1+1):ℝ)/1000000000000) ≤ 0.1022 := by
  norm_num [Finset.sum_range_succ,coeff,List.getD]

theorem amount_le {Γ : ChannelLaw} (hc : Calibrated P Γ) (hM : 0.393 ≤ mixed Γ 2 0)
    {j : ℕ} (hj : 0 < j) : taggedAmount rate Γ j ≤ 0.012 := by
  have hz := price₂ hc hM
  have hu : highBlueR rate Γ 1 1 ≤ 0.103625 := by
    linarith only [blue_linear Γ,hz,rate₁ hc hM]
  have h₁ := (blue_anti Γ hj (le_refl 1)).trans hu
  have h₂ : (∑ t ∈ range 24, (coeff (t+1+1):ℝ)/1000000000000 *
      highBlueR rate Γ j (t+1+1)) ≤ 0.1022*0.056 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right sum_coeff (by norm_num : (0:ℝ) ≤ 0.056))
    rw [Finset.sum_mul]
    exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
      ((blue_anti Γ hj (show 2 ≤ t+1+1 by omega)).trans hz) (by positivity)
  unfold taggedAmount
  rw [sum_range_succ' _ 24]
  have h₃ : (coeff 1:ℝ)/1000000000000*highBlueR rate Γ j 1 ≤ 0.0532*0.103625 :=
    mul_le_mul (by norm_num [coeff,List.getD]) h₁
      (highBlueR_nonneg rate_pos.le Γ j 1) (by norm_num)
  exact le_trans (add_le_add h₂ h₃) (by norm_num)

#print axioms amount_le
end Response.SATSign.Tagged
