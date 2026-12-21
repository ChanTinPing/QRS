module

public import SATDotRayBudget
public import SATDotRayDiagAll
public import SATDotRayTested
public import SATDotNorthScalarActual
@[expose] public section
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom.Markov.Schur
open Finset Filter Topology
open Response.SAT Response.SATSign.DotMoment
open Response.SATModel.Boundary (prior rate)
open NorthCert
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
attribute [local irreducible] A Response.SATSign.Middle.NorthFinite.score

theorem actual_capped
    (hz : NorthCert.Kernel.ZSpec (moments Arms.w Arms.u Arms.v) RayMom.z)
    (hlow : (∑ i, PackBill.packet i) = Proposed.cash)
    (hhigh : (∑ i, PackBill.hpack i) = Proposed.hcash)
    (ho : ∀ i j : RayIndex, j < i → scaleEta * Arms.core (rayS i) (rayT i) (rayS j) (rayT j) ≤
         decodeZ rayY (A i j)*weight (rayS i))
    {ν : ChannelLaw} (hc : Calibrated prior ν) (hκ : 0.74 ≤ physicalKappa rate ν)
    (hl : 0.315 ≤ mixed ν 2 0) (hu : mixed ν 2 0 ≤ 0.393) :
    ∀ᶠ k in atTop, approx ν k < -(1/10^15) := by
  have hd : ∀ i : RayIndex, scaleEta * (Arms.core (rayS i) (rayT i) (rayS i) (rayT i)
      + (toll i + 0.00030)) ≤ decodeZ rayY (A i i) * weight (rayS i) := by
    unfold A Arms.core
    exact NorthCert.Kernel.diagonal_upper (moments Arms.w Arms.u Arms.v) RayMom.z
      (xs := NorthCert.xs0) hz (by rw [hlow]; exact Diag.r0) NorthCert.hlen
  have hf : finiteScore ν < 0 :=
    Arms.from_triangle (ν := ν) hc hκ hl hu (A := A) A_symmetric actual_windows toll ho hd
      (c := rayErr) le_rfl
  have ht : tests (∑ i, PackBill.hpack i) := by rw [hhigh];exact NorthCert.tested
  filter_upwards [capped_from_rows hc hκ hu ht] with k hk
  linarith only [hk,hf]

#print axioms actual_capped
end Response.SATSign.Middle.NorthFinite.Atom.Markov.Schur
