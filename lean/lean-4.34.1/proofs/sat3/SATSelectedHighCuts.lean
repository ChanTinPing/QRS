module

public import Response.SATSign.FaceHighStationary
public import Response.SATSign.FaceHighDualActual
public import Response.SAT.GBox
public import Response.SATModel.Boundary
@[expose] public section

/-! The selected stationary channel satisfies the actual common-warning cut. -/

noncomputable section
namespace Response.SATSign
open Finset MeasureTheory
open Response.SAT
open SATModel.Boundary (rate rate_pos regular stationary in_box)
local notation "selectedPrior" => SATModel.Boundary.prior

/-- The high-posterior verifier and the low-price comparison use the same
price on the real warning pair. -/
theorem warningPressure_eq_kappa (d : ℝ) (ν : ChannelLaw) :
    actualWarningPressure (2*d) ν = Frame.kappa d ν := by
  unfold actualWarningPressure Frame.kappa Frame.dust Reflection.hit highPressure
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [sub_sub_cancel, div_eq_mul_inv]
  ring

/-- The second moment in the weighted star is the observed channel's
second moment when that channel is fixed by the stationary update. -/
theorem selected_weighted_star_second {ν : ChannelLaw} (hcal : Calibrated selectedPrior ν)
    (hfix : ν = transform rate ν) :
    (∫ u, like u * ((report u.1.2 u.2.2).val)^2 ∂stars rate ν) = mixed ν 2 0 := by
  have hg : Measurable (mono 2 0) := by unfold mono; fun_prop
  have h := transform_mean hcal (regular.positive rate) hg
  rw [← hfix] at h
  have he (u : Input × Input) : mono 2 0 (send u) = ((report u.1.2 u.2.2).val)^2 := by
    change ((report u.1.2 u.2.2).val)^2 * _^0 = _
    rw [pow_zero, mul_one]
  simpa only [he, mixed] using h.symm

theorem selected_common_warning_mass_pos : 0 < 1 - 2 * lawMoment selectedPrior 1 := by
  have h := (Frame.four_box in_box).first
  change lawMoment selectedPrior 1 ≤ 0.4292 at h
  linarith only [h]

/-- The true common-warning cut, with the physical second moment and the
certified selected prior. The retained row cutoff is any finite T. -/
theorem selected_high_stationary_cut {ν : ChannelLaw} (hcal : Calibrated selectedPrior ν)
    (hfix : ν = transform rate ν) (J T : ℕ) :
    let m := lawMoment selectedPrior 1
    let H := 1-2*m
    let p := highBluePoissonHit rate ν
    let δ := fun j => highBlueFiniteDelta rate ν (armPrior rate selectedPrior) j T
    H*p 1+δ 1+(p 1*(H*p 2+δ 2)+p 2*δ 1)/2+
      (∑ j ∈ range J, (H*p (j+2)+δ (j+2))^2/H) ≤ m-mixed ν 2 0 := by
  have hm := selected_common_warning_mass_pos
  simp only [lawMoment, pow_one] at hm
  simpa only [lawMoment, pow_one] using
    highBlue_stationary_cut regular hcal rate_pos.le stationary
      (selected_weighted_star_second hcal hfix) hm J T

end Response.SATSign
