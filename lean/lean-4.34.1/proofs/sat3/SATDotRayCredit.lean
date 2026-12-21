module

public import SATDotRayTray
public import SATDotRayDiff
@[expose] public section
open Finset MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom.Race
open Response.SAT Response.SAT.Reflection Response.SAT.Reflection.Ray
open Response.SATSign.Schur (binMass binMass_nonneg)
open Response.SATModel.Field.Mesh.Ray (point coin pin pin_eval point_pos coin_nn)
open Response.SATModel.Boundary (prior)
open Markov.Schur (y)
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096



open Response.SATModel.Field.Mesh.Ray (pin_live)
def credit (ν Q0 : ChannelLaw) :=
  seriesFee (merge (merge ref Q0) (m1 ν)) ref - seriesFee (merge (merge ref Q0) m0) ref

theorem blind_calibrated : calibrated prior m0 := calibrated_hit (End.blind_cal _) (End.blind_cal _)
theorem shown_sum {ν Q0 : ChannelLaw} (hv : Calibrated prior ν) (hq : calibrated prior Q0) :
    HasSum (shown ν Q0) (credit ν Q0) := by
  have hs : safe pin := pin_live
  have hh := SATModel.Boundary.regular.avoid_safe
  have ha := (End.blind_cal pin).push hq mult_cont mult_affine
  have h₁ := merge_safe ha (calibrated_hit hv hv) (hs.mult_push hh) hh
  have h₂ := merge_safe ha blind_calibrated (hs.mult_push hh) hh
  change SafeArm (merge (merge ref Q0) (m1 ν)) at h₁
  change SafeArm (merge (merge ref Q0) m0) at h₂
  apply ((series_total h₁ ref).sub (series_total h₂ ref)).congr_fun
  intro o
  simp only [partialBill,shown,propagated,deltaF]
  ring

theorem credit_sum {ν Q0 : ChannelLaw} (hv : Calibrated prior ν) (hq : calibrated prior Q0) :
    HasSum (tally ν Q0) (credit ν Q0) :=
  transpose (tray_nonneg hv Q0) (tray_sum ν hv Q0) (shown_sum hv hq) (tally_sum ν Q0)

theorem flux_sum {ν : ChannelLaw} (hv : Calibrated prior ν) :
    HasSum (fun a : ix => Flux.response ν a.1 a.2 * Flux.gainRow ν a.1 a.2 / weight a.1)
      (R m0 (m1 ν) ref ref) := by
  have he : R m0 (m1 ν) ref ref = credit ν (m1 ν) - credit ν m0 := by unfold R credit;ring
  rw [he]
  exact ((credit_sum hv (show calibrated prior (m1 ν) from calibrated_hit hv hv)).sub
    (credit_sum hv blind_calibrated)).congr_fun (fun x => (tally_diff hv x).symm)

theorem flux_lim {ν : ChannelLaw} (hv : Calibrated prior ν) :
    Tendsto (fun n => Flux.readFull n n (Flux.response ν) (Flux.gainRow ν)) atTop
      (𝓝 (R m0 (m1 ν) ref ref)) := by
  have ht := (flux_sum hv).comp square_top
  simpa only [Function.comp_def,sum_product,Flux.readFull] using ht

#print axioms flux_lim
end Response.SATSign.Middle.NorthFinite.Atom.Race
