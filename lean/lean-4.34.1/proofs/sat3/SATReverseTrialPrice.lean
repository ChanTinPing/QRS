module

public import SATReverseLedgerFee
@[expose] public section

/-! XXVI (8): physical socket experiment. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER Reveal
variable {d : ℕ} {K : Arms d} {ν κ : SAT.ChannelLaw}


theorem inv_alive (x y : UnitInterval) : (SAT.alive (neg x) (neg y)).val = 1 - x.val * y.val := by
  change SAT.W (1-x.val) (1-y.val) = _
  unfold SAT.W
  ring

theorem edgeTrialPrice_actual (A : VPost K ν) (B : CPost K κ) (x : Point) (hx : edgeGood A B x) :
    edgeTrialPrice A B x = (edgeTrial A B x hx).price edgeBits edgeMask := by
  let t := edgeTrial A B x hx
  have hp : MeasurePreserving (fun u : Fin 2 → Q d => (u 1,u 0)) t.ground
      (lineKernel K (vp x,cp x)) := by
    rw [lineKernel,Kernel.parallelComp_apply]
    exact Measure.measurePreserving_swap.comp (measurePreserving_piFinTwo t.ref)
  let f := fun u : Q d × Q d=>charged (ledger A B ((vp x,cp x),u))
  have hf : Measurable f := (charged_meas.comp (ledger_law A B).measurable).comp
    measurable_prodMk_left
  change (∫ z,f z ∂lineKernel K (vp x,cp x)) = t.price edgeBits edgeMask
  rw [←hp.map_eq,integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable,Trial.price]
  apply integral_congr_ae
  refine .of_forall fun u=>?_
  dsimp only
  rw [edge_partition,edge_partition]
  change Observation.logCost
    ((SAT.alive (neg (A.post (vp x) (u 1))) (neg (B.post (cp x) (u 0)))).val /
    (SAT.alive (neg (Vprior (vp x))) (neg (Cprior (cp x)))).val) = _
  rw [inv_alive,inv_alive]
  rfl

#print axioms edgeTrialPrice_actual
end Response.SATModel.ReverseReport.Cavity
