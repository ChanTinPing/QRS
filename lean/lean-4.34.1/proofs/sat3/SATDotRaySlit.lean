module

public import SATDotRayNegative
public import SATDotNorthMinusBounds
@[expose] public section

namespace Response.SATSign.Middle.NorthFinite.Arms
open Response.SAT
open Response.SATModel.Boundary (prior)

theorem slit_actual {μ : ChannelLaw} (hc : Calibrated prior μ) {M N : ℕ}
    (hM : 400 ≤ M) (hN : 121 ≤ N) :
    2 * (crossS μ M + crossT μ M N) < 0.095 * shortMass μ M + 0.00000553 :=
  slit_cost hc (neg_tail hc hM hN).1 (neg_tail hc hM hN).2

#print axioms slit_actual
end Response.SATSign.Middle.NorthFinite.Arms

