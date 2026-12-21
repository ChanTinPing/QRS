module

public import SATDotRayComposed
public import SATDotRayZAll
public import SATDotRayCashAll
public import SATDotRayHighCashAll
@[expose] public section

/-! True middle-window score: no matrix, tariff, moment, or analytical
witness remains as a hypothesis. The stationarity and κ hypotheses are
those of the global maximizer reduction, not required of all channels. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom.Markov.Schur
open Response.SAT Response.SATSign.DotMoment
open Response.SATModel.Boundary (prior rate)
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem middle_actual {ν : ChannelLaw} (hc : Calibrated prior ν)
    (ht : ν = transform rate ν) (hκ : 0.74 ≤ physicalKappa rate ν)
    (hl : 0.315 ≤ mixed ν 2 0) (hu : mixed ν 2 0 ≤ 0.393) :
    SAT.score rate ν < 0 :=
  resolved RayMoment.Generated.zspec
    (PackBill.finish.trans (show PackBill.cash = NorthCert.Proposed.cash from rfl))
    (PackBill.hfinish.trans (show PackBill.hcash = NorthCert.Proposed.hcash from rfl))
    hc ht hκ hl hu

#print axioms middle_actual
end Response.SATSign.Middle.NorthFinite.Atom.Markov.Schur
