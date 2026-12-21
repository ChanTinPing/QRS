module

public import SATDotSelectedMiddle
public import SATDotActualLowCore
@[expose] public section

/-! No remaining estimate on a stationary report is assumed. This
statement concerns the score, not the finite random-graph realization. -/
noncomputable section
namespace Response.SATSign
open Response.SAT
open SATModel.Boundary (prior rate StationaryBill)

theorem selected_stationary_bill : StationaryBill 0 :=
  stationary_of_low @Middle.actual_low_score

theorem selected_score_nonpositive (ν : ChannelLaw) (hc : Calibrated prior ν) :
    score rate ν ≤ 0 :=
  SATModel.Boundary.gain selected_stationary_bill ν hc

#print axioms selected_stationary_bill
#print axioms selected_score_nonpositive
end Response.SATSign
