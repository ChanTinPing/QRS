module

public import Response.SATModel.Release
public import SATDotMomentCore
public import SATMidReveal
@[expose] public section

/-! Three tests for the selected stationary score. The middle numerical
test is needed only above the physical pressure cutoff. Both meeting
points are delegated to a closed exterior interval; the pressure
equality itself is covered by the analytical reveal comparison. -/
noncomputable section
namespace Response.SATSign
open Response.SAT
open SATModel.Boundary (prior rate StationaryBill)

theorem physical_price_eq (d : ℝ) (ν : ChannelLaw) :
    DotMoment.physicalKappa d ν = Frame.kappa d ν := rfl

theorem stationary_of_three
    (low : ∀ {ν : ChannelLaw}, Calibrated prior ν → ν = transform rate ν →
      mixed ν 2 0 ≤ 0.315 → score rate ν ≤ 0)
    (mid : ∀ {ν : ChannelLaw}, Calibrated prior ν → ν = transform rate ν →
      0.74 ≤ DotMoment.physicalKappa rate ν →
      0.315 ≤ mixed ν 2 0 → mixed ν 2 0 ≤ 0.393 → score rate ν < 0)
    (high : ∀ {ν : ChannelLaw}, Calibrated prior ν → ν = transform rate ν →
      0.393 ≤ mixed ν 2 0 → score rate ν ≤ 0) :
    StationaryBill 0 := by
  intro ν hc hf
  rcases le_or_gt (mixed ν 2 0) 0.315 with hl|hl
  · exact low hc hf hl
  rcases le_or_gt 0.393 (mixed ν 2 0) with hh|hh
  · exact high hc hf hh
  rcases le_or_gt (Frame.kappa rate ν) 0.74 with hk|hk
  · exact SelectedReveal.selected_mid_sign hc hf hl.le hk
  · exact (mid hc hf (by rw [physical_price_eq]; exact hk.le) hl.le hh.le).le

#print axioms stationary_of_three
end Response.SATSign
