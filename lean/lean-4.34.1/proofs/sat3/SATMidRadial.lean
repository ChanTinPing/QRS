module

public import SATMidSignal
@[expose] public section

/-! The actual output response is the positive average of the two
radial transfers at the same points as the squared input defect. -/

noncomputable section
namespace Response.SATSign.Middle
open MeasureTheory
open SAT
local notation "P" => SATModel.Boundary.prior

private theorem radialTransfer_ofReal (a b v D p x : ℝ) (j t : ℕ) (hD : D^2=(b+a*v)^2) :
    nullRadialTransfer a b v D p x (j,t) = (nullInsertSecond a b v x j t p:ℂ) := by
  unfold nullRadialTransfer nullRadialMap nullRadialVector nullInsertSecond nullInsertMap nullInsertDen
  push_cast
  have hDc : (D:ℂ)^2=((b:ℂ)+(a:ℂ)*(v:ℂ))^2 := by exact_mod_cast hD
  rw [hDc]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring


theorem transfer_eq (aligned : Bool) (p x : ℝ) (i : Index) :
    nullPriorRadialTransfer aligned p x i =
      ((∫ u, curvature aligned i u x p ∂nullPriorArms : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  unfold nullPriorRadialTransfer
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun u => ?_
  let U := (nullPriorValues u).1
  let V := (nullPriorValues u).2
  cases aligned
  · exact radialTransfer_ofReal V (-V) V (V*(1-V)) p x i.1 i.2 (by ring)
  · exact radialTransfer_ofReal U (1-U-V) V ((1-U)*(1-V)) p x i.1 i.2 (by ring)

def image (i : Index) (x p : ℝ) :=
  (nullPriorRadialTransfer true p x i).re + (nullPriorRadialTransfer false p x i).re

theorem weighted_image (i : Index) (w : Sample) :
    weighted (image i) w =
      (∫ u, signal true i (u,w) ∂nullPriorArms) + ∫ u, signal false i (u,w) ∂nullPriorArms := by
  simp only [signal,weighted,image,transfer_eq,Complex.ofReal_re,mul_add,integral_const_mul]

attribute [local instance] arm_prob

variable {ν : ChannelLaw}

theorem image_int (hcal : Calibrated P ν) (i : Index) :
    Integrable (weighted (image i)) (draw ν) := by
  rw [funext (weighted_image i)]
  exact (signal_int hcal true i).integral_prod_right.add (signal_int hcal false i).integral_prod_right

theorem sampled_output (hcal : Calibrated P ν) (i : Index) :
    (∫ w, weighted (image i) w ∂draw ν) = reply ν i := by
  rw [funext (weighted_image i),
    integral_add (signal_int hcal true i).integral_prod_right
      (signal_int hcal false i).integral_prod_right,signal_sum hcal,signal_sum hcal,reply_eq hcal]

end Response.SATSign.Middle
