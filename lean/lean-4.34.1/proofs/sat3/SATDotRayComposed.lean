module

public import SATDotRayBothLimit
public import SATDotRayActual
public import NorthReadAll
@[expose] public section
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom.Markov.Schur
open Finset Filter Topology
open Response.SAT Response.SATSign.DotMoment
open Response.SATModel.Boundary (prior rate)
open NorthCert
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

theorem resolved
    (hz : NorthCert.Kernel.ZSpec (moments Arms.w Arms.u Arms.v) RayMom.z)
    (hlow : (∑ i, PackBill.packet i) = Proposed.cash)
    (hhigh : (∑ i, PackBill.hpack i) = Proposed.hcash)
    {ν : ChannelLaw} (hc : Calibrated prior ν) (ht : ν = transform rate ν)
    (hκ : 0.74 ≤ physicalKappa rate ν)
    (hl : 0.315 ≤ mixed ν 2 0) (hu : mixed ν 2 0 ≤ 0.393) :
    SAT.score rate ν < 0 :=
  Race.negative hc ht (actual_capped hz hlow hhigh (Kernel.off_diagonal _ hz) hc hκ hl hu)

#print axioms resolved
end Response.SATSign.Middle.NorthFinite.Atom.Markov.Schur
