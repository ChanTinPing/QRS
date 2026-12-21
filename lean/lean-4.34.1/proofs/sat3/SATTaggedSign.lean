module

public import SATTaggedClosed
public import SATMidBridge
@[expose] public section

/-! The upper portion of the remaining stationary interval. The
calibrated prior and warning rate here are the *selected* ones, not
parameters of the certificate generator. -/
namespace Response.SATSign
open Response.SAT
open SATModel.Boundary (rate)
local notation "P" => SATModel.Boundary.prior

theorem selected_upper393_price {ν : ChannelLaw} (hcal : Calibrated P ν)
    (hfix : ν = transform rate ν) (hl : 0.393 ≤ mixed ν 2 0) : Frame.kappa rate ν < 0.74 := by
  rcases le_total (mixed ν 2 0) 0.405 with hm|hm
  · exact Tagged.Packing.Book.closed hcal hfix hl hm
  · exact selected_upper_mid_price hcal hfix hm

theorem selected_upper393_sign {ν : ChannelLaw} (hcal : Calibrated P ν)
    (hfix : ν = transform rate ν) (hl : 0.393 ≤ mixed ν 2 0) : score rate ν ≤ 0 :=
  SelectedReveal.selected_mid_sign hcal hfix ((by norm_num : (0.315:ℝ) ≤ 0.393).trans hl)
    (selected_upper393_price hcal hfix hl).le

#print axioms selected_upper393_price
#print axioms selected_upper393_sign
end Response.SATSign