module

public import SATDotRayMajor
public import SATDotRayCredit
@[expose] public section
open Finset MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom.Race
open Response.SAT Response.SAT.Reflection.Ray
open Response.SAT.Reflection hiding rate
open Response.SATModel.Boundary (prior rate regular rate_pos stationary)
open Response.SATModel.Field.Mesh.Ray (pin pin_live)
open Markov.Schur (approx totalLoss)
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem unit_lim {ν : ChannelLaw} (hv : Calibrated prior ν) :
    Tendsto (fun k => Flux.energy k k (Flux.response ν)) atTop
      (𝓝 (P m0 (m1 ν) (pureArm m0) (pureArm m0))) := by
  have h := P_lim regular blind_calibrated (calibrated_hit hv hv) (pure_live regular blind_calibrated)
  change Tendsto (fun n => Reflection.Ray.charge n (propagated m0 (m1 ν) (pureArm m0))) _ _ at h
  have eq : propagated m0 (m1 ν) (pureArm m0) = deltaF m0 (m1 ν) := by
    rw [propagated,pure_merge,pure_merge]
  simp_rw [eq,unit_energy] at h
  exact h

def exactRent (ν : ChannelLaw) (k : ℕ) :=
  scaleEta * (Reflection.Ray.charge k (propagated m0 (m1 ν) ref) +
    Flux.readFull k k (Flux.response ν) (Flux.gainRow ν) +
    0.0002 * Flux.energy k k (Flux.response ν) + 2 * 0.0000152^2 / 0.0002) - totalLoss ν k

theorem exact_limit {ν : ChannelLaw} (hv : Calibrated prior ν) :
    Tendsto (exactRent ν) atTop
      (𝓝 (scaleEta * (Q m0 (m1 ν) ref + 0.0002*P m0 (m1 ν) (pureArm m0) (pureArm m0) +
       2*0.0000152^2/0.0002) - penalty rayR (End.blind prior) ν)) := by
  have hs : safe pin := pin_live
  have hq : Q m0 (m1 ν) ref = P m0 (m1 ν) ref ref + R m0 (m1 ν) ref ref :=
    sum_Q regular blind_calibrated (calibrated_hit hv hv) hs (End.blind_cal pin)
  rw [hq]
  have h := P_lim regular blind_calibrated (calibrated_hit hv hv) (blind_live pin_live)
  exact (tendsto_const_nhds.mul (((h.add (flux_lim hv)).add
    (tendsto_const_nhds.mul (unit_lim hv))).add tendsto_const_nhds)).sub (Tangent.loss_limit hv)

theorem negative {ν : ChannelLaw} (hv : Calibrated prior ν) (ht : ν = transform rate ν)
    (h : ∀ᶠ k in atTop, approx ν k < -(1/10^15)) : SAT.score rate ν < 0 := by
  have hp : 0 ≤ scaleEta := by norm_num [scaleEta]
  have hl := le_of_tendsto (exact_limit hv) (b := -(1/10^15)) (by
    filter_upwards [h] with k hk
    unfold exactRent
    refine le_trans ?_ hk.le
    unfold approx
    gcongr
    exact pos_full ν hv k)
  have hq : Q m0 (m1 ν) Tangent.atBlind ≤ Q m0 (m1 ν) ref +
    0.0002 * P m0 (m1 ν) (pureArm m0) (pureArm m0) + 2*0.0000152^2/0.0002 := truth_real hv
  apply (Tangent.majorant hv ht).trans_lt
  apply mul_neg_of_pos_of_neg (mul_pos (by norm_num) rate_pos)
  linarith only [hl,mul_le_mul_of_nonneg_left hq hp]

#print axioms negative
end Response.SATSign.Middle.NorthFinite.Atom.Race
