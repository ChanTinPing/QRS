module

public import SATDotRayReversal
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



theorem blind_gain (ν : ChannelLaw) (hv : Calibrated prior ν) (u : Arms.Idx) (a : ix) :
    (∫ z, priceRead u a z ∂(Perspective.report ν).toMeasure) -
    (∫ z, priceRead u a z ∂(Perspective.report (End.blind prior)).toMeasure) =
      Perspective.gain (Perspective.report ν) (Arms.v u) (a.1+2) a.2 := by
  let G := fun z => Perspective.F (Arms.v u) (a.1+2) z * Perspective.price (Arms.v u) a.2 z
  have hG : Continuous G := (Perspective.fc (Arms.v_mem u) _).mul (Perspective.pc (Arms.v_mem u) _)
  have hc : Continuous (priceRead u a) :=
    ((Perspective.fc (Arms.v_mem u) _).comp continuous_snd).mul
      ((Perspective.pc (Arms.v_mem u) _).comp continuous_fst)
  have hb := End.blind_eq prior
  have hB : ∀ᵐ p ∂(Perspective.report (End.blind prior)).toMeasure, p.2.val = p.1.val :=
    End.diagonal.push mult_cont End.diagonal.prod hb hb
  have he : (∫ z, priceRead u a z ∂(Perspective.report (End.blind prior)).toMeasure) =
      ∫ z, G z.1 ∂(Perspective.report ν).toMeasure := by
    rw [(Perspective.report_calibrated hv G hG).1,
      ←(Perspective.report_calibrated (End.blind_cal prior) G hG).1]
    apply integral_congr_ae
    filter_upwards [hB] with z hz
    simp only [priceRead,Subtype.ext hz,G]
  rw [he,←integral_sub (compact_int hc) (compact_int (show Continuous (fun z : Input => G z.1) from hG.comp continuous_fst)),Perspective.gain]
  simp only [priceRead,G,sub_mul]

theorem tally_diff {ν : ChannelLaw} (hv : Calibrated prior ν) (a : ix) :
    tally ν (m1 ν) a - tally ν m0 a =
      Flux.response ν a.1 a.2 * Flux.gainRow ν a.1 a.2 / weight a.1 := by
  rw [tally,tally,←mul_sub,←sum_sub_distrib,Flux.gainRow,Arms.negRead,mul_sum,mul_sum,sum_div]
  apply sum_congr rfl
  intro u _
  rw [m0,m1,reverse_eval,reverse_eval,←mul_sub,←mul_sub,blind_gain ν hv]
  unfold y Observation.coeff weight
  ring

#print axioms tally_diff
end Response.SATSign.Middle.NorthFinite.Atom.Race
