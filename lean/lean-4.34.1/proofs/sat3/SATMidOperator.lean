module

public import SATMidLattice
@[expose] public section

/-! Identify the action of a bounded radial operator on the actual
calibrated direction. No integrability of the squared norm of a sampled
ray is assumed. -/

noncomputable section
namespace Response.SATSign.Middle
open MeasureTheory
open SAT
open SATModel.Boundary (rate)
open scoped RealInnerProductSpace
local notation "P" => SATModel.Boundary.prior

variable {ν : ChannelLaw} {K : Space →L[ℝ] Space}

def test (c : Space) (j : Index) (w : Sample) :=
  (c j * root j) * weighted (generator j) w

theorem input_inner (hcal : Calibrated P ν) (c : Space) :
    (∫ w, ∑' j, test c j w ∂draw ν) = ⟪c,input hcal⟫ := by
  have hi (j : Index) : Integrable (test c j) (draw ν) :=
    (weighted_int ν (count_smooth j).curv).const_mul _
  have hh := has_inner c (input hcal)
  have hs : Summable (fun j => ∫ w, ‖test c j w‖ ∂draw ν) := by
    refine hh.summable.norm.congr fun j => ?_
    have hn : (∫ w, ‖test c j w‖ ∂draw ν) =
        ∫ w, ‖c j * root j‖ * weighted (generator j) w ∂draw ν := by
      apply integral_congr_ae
      filter_upwards [draw_time ν] with w hw
      rw [test,norm_mul,Real.norm_of_nonneg (input_nn j w hw)]
    rw [hn,integral_const_mul,sampled_input hcal]
    have hp : 0 ≤ nullSquaredDefect ν j := by
      rw [← sampled_input hcal]
      exact integral_nonneg_of_ae ((draw_time ν).mono fun w hw => input_nn j w hw)
    change ‖c j * (root j * nullSquaredDefect ν j)‖ = _
    rw [← mul_assoc,norm_mul,Real.norm_of_nonneg hp]
  apply (hasSum_integral_of_summable_integral_norm hi hs).unique
  refine hh.congr_fun fun j => ?_
  unfold test
  rw [integral_const_mul,sampled_input hcal,mul_assoc]
  rfl

theorem Represents.apply (hK : Represents K) (hcal : Calibrated P ν) (i : Index) :
    K (input hcal) i = root i * reply ν i := by
  let e : Space := lp.single 2 i 1
  let c := ContinuousLinearMap.adjoint K e
  have hc (z : Space) : ⟪c,z⟫ = K z i := by
    rw [show c = ContinuousLinearMap.adjoint K e from rfl,
      ContinuousLinearMap.adjoint_inner_left]
    change ⟪(lp.single 2 i (1 : ℝ) : Space), K z⟫ = K z i
    rw [lp.inner_single_left, Real.inner_apply, one_mul]
  rw [← hc,← input_inner hcal,← sampled_output hcal,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [draw_valid hcal] with w hw
  obtain ⟨hx,hp⟩ := hw
  have h := ((has_inner c (ray hx hp)).mul_left (price w)).tsum_eq
  rw [hc,hK hx hp] at h
  have he (j : Index) : test c j w = price w * (c j * ray hx hp j) := by
    change (c j * root j) * (price w * generator j w.1.1.val (point w)) =
      price w * (c j * (root j * generator j w.1.1.val (point w)))
    ring
  simp only [he]
  rw [h,weighted]
  ring

/-- This is the actual curvature in the selected score theorem. A continuous
operator need only be tested on the elementary real generating rays. -/
theorem Represents.cost (hK : Represents K) (hcal : Calibrated P ν) :
    Reflection.costPair rate (End.blind P) ν =
      2 * rate ^ 2 * ⟪input hcal,K (input hcal)⟫ := by
  apply (blind_cost_sum hcal).unique
  refine ((has_inner (input hcal) (K (input hcal))).mul_left (2*rate^2)).congr_fun fun i => ?_
  rw [hK.apply hcal]
  change _ = 2*rate^2*(root i*nullSquaredDefect ν i*(root i*reply ν i))
  rw [← root_sq]
  ring

end Response.SATSign.Middle
