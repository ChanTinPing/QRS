module

public import SATMidQuadratic
public import SATNullRadialExpectation
public import SATNullInsertRead
@[expose] public section

/-! Sampling the inserted readout by a single pair and the two true prior arms. -/

noncomputable section
namespace Response.SATSign.Middle
open MeasureTheory
open ER (Law UnitInterval)
open SAT
open SATModel.Boundary (regular rate)
local notation "P" => SATModel.Boundary.prior

abbrev blindArm := armPair rate (End.blind P)

theorem blind_arm : blindArm = End.blind (armPrior rate P) :=
  mixed_ext fun s t =>
    (End.diag_moment ((End.blind_cal P).arm rate) (End.diagonal.arm (End.blind_eq P) rate) s t).trans
      (End.diag_moment (End.blind_cal _) (End.blind_eq _) s t).symm

def pairLaw (ν : ChannelLaw) := pushPair mult_cont ν ν

def probe (z : Input × Input) : Arms :=
  ((z.2.2,z.2.2),(nullInsertSurvival z.2.1 z.1.1,nullInsertSurvival z.2.1 z.1.2))

theorem probe_meas : Measurable probe := by
  unfold probe nullInsertSurvival
  fun_prop

private def mirrored (p : Input) : Arms := ((p.2,p.2),(p.1,p.1))

private theorem mirrored_meas : Measurable mirrored := by unfold mirrored; fun_prop

private theorem mirrored_law : nullPriorArms.map mirrored = coupled blindArm blindArm := by
  let diag (x : UnitInterval) : Input := (x,x)
  have hm : Measurable diag := by unfold diag; fun_prop
  have hs : nullPriorArms.map Prod.swap = nullPriorArms :=
    Measure.measurePreserving_swap.map_eq
  change nullPriorArms.map (Prod.map diag diag ∘ Prod.swap) = _
  rw [← Measure.map_map (hm.prodMap hm) measurable_swap,hs,blind_arm]
  exact (Measure.map_prod_map _ _ hm hm).symm

/-- The fresh pair is sampled first. The other two inputs have exactly the
unbiased arm distribution, and do not depend on the pair. -/
theorem probe_law (ν : ChannelLaw) :
    ((pairLaw ν).toMeasure.prod nullPriorArms).map probe =
      coupled blindArm (extend blindArm ν ν) := by
  let _ : IsProbabilityMeasure nullPriorArms := by unfold nullPriorArms; infer_instance
  have h : (pairLaw ν).toMeasure = (coupled ν ν).map (pairWith mult) := rfl
  have hs : ((coupled ν ν).prod nullPriorArms).map Prod.swap =
      nullPriorArms.prod (coupled ν ν) := Measure.measurePreserving_swap.map_eq
  have hm : (nullPriorArms.map mirrored).prod (coupled ν ν) =
      (nullPriorArms.prod (coupled ν ν)).map (Prod.map mirrored id) := by
    simpa only [Measure.map_id] using
      Measure.map_prod_map nullPriorArms (coupled ν ν) mirrored_meas measurable_id
  rw [h,← Measure.map_id (μ := nullPriorArms),Measure.map_prod_map _ _
    (pair_cont mult_cont).measurable measurable_id,
    Measure.map_map probe_meas ((pair_cont mult_cont).measurable.prodMap measurable_id),
    ← joined_measure,← mirrored_law,hm,← hs,
    Measure.map_map (mirrored_meas.prodMap measurable_id) measurable_swap,
    Measure.map_map join_meas ((mirrored_meas.prodMap measurable_id).comp measurable_swap)]
  rfl

def display (aligned : Bool) (z : Input × Input) : Arms :=
  if aligned then (probe z).swap else probe z

theorem display_meas (aligned : Bool) : Measurable (display aligned) := by
  cases aligned
  · exact probe_meas
  · exact measurable_swap.comp probe_meas

theorem display_law (ν : ChannelLaw) (aligned : Bool) :
    ((pairLaw ν).toMeasure.prod nullPriorArms).map (display aligned) =
      if aligned then coupled (extend blindArm ν ν) blindArm
      else coupled blindArm (extend blindArm ν ν) := by
  cases aligned
  · exact probe_law ν
  · change ((pairLaw ν).toMeasure.prod nullPriorArms).map (Prod.swap ∘ probe) =
      coupled (extend blindArm ν ν) blindArm
    rw [← Measure.map_map measurable_swap probe_meas,probe_law]
    exact Measure.measurePreserving_swap.map_eq

end Response.SATSign.Middle
