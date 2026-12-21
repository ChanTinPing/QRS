module

public import SATDotNorthMinusMixed
public import SATDotNorthMinusGain
@[expose] public section

/-! Connect the oriented second branch from the finite kernel directly
to the Jensen row; no approximation on the old prior is used here. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Arms
open Response.SAT Response.SATSign.DotMoment
open Response.SATModel.Boundary (prior)
open Finset

theorem negRead_eq {ν : ChannelLaw} (hc : Calibrated prior ν) (s t : ℕ) :
    HasSum (fun k : ℕ × ℕ => Atom.branch w v v (fun a => -v a) s t k.1 k.2 *
      jointDefect prior ν k.1 k.2) (negRead ν (s+2) t) := by
  have h : HasSum (fun k : ℕ × ℕ => ∑ i, w i *
      (Perspective.entry (v i) (s+2) t k * jointDefect prior ν k.1 k.2))
      (∑ i, w i * (v i^(s+2+t)*Perspective.gain (Perspective.report ν) (v i) (s+2) t)) :=
    hasSum_sum fun i _ => (Perspective.entry_integral hc (v_mem i) (s+2) t).mul_left (w i)
  simpa only [Atom.branch,negRead,sum_mul,mul_assoc,Perspective.entry,Perspective.fi,
    Perspective.po] using h

#print axioms negRead_eq
end Response.SATSign.Middle.NorthFinite.Arms
