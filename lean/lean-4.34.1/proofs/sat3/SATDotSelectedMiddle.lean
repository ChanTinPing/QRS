module

public import SATDotSelectedCases
public import SATDotRayFinal
public import SATTaggedSign
@[expose] public section

/-! The true selected prior, both physical high/weak-pressure signs,
and the full middle certificate. Only the independent small-moment
test appears as an input to this step. -/
noncomputable section
namespace Response.SATSign
open Response.SAT
open SATModel.Boundary (prior rate StationaryBill)

theorem stationary_of_low
    (low : ∀ {ν : ChannelLaw}, Calibrated prior ν → ν = transform rate ν →
      mixed ν 2 0 ≤ 0.315 → score rate ν ≤ 0) :
    StationaryBill 0 :=
  stationary_of_three @low
    @Middle.NorthFinite.Atom.Markov.Schur.middle_actual @selected_upper393_sign

#print axioms stationary_of_low
end Response.SATSign
