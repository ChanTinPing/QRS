module

public import Response.SAT.Fresh
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT
open ER (Law)
open Observation

def doJoin (w : Arms × Arms) : Arms := joinArm w.1 w.2

theorem join_meas : Measurable doJoin := by
  unfold doJoin joinArm
  have hm := (pair_cont mult_cont).measurable
  have ha := (pair_cont avoid_cont).measurable
  exact measurable_fst.fst.prodMk (hm.comp (measurable_fst.snd.prodMk (ha.comp measurable_snd)))

theorem joined_measure (A B μ ν : ChannelLaw) :
    ((coupled A B).prod (coupled μ ν)).map doJoin =
      coupled A (extend B μ ν) := by
  have he : (extend B μ ν).toMeasure =
      (B.toMeasure.prod (coupled μ ν)).map
        ((pairWith mult) ∘ Prod.map id (pairWith avoid)) := by
    change (B.toMeasure.prod ((coupled μ ν).map (pairWith avoid))).map (pairWith mult) = _
    rw [← Measure.map_map (pair_cont mult_cont).measurable
      (measurable_id.prodMap (pair_cont avoid_cont).measurable),
      ← Measure.map_prod_map _ _ measurable_id (pair_cont avoid_cont).measurable,Measure.map_id]
  have hg := (pair_cont mult_cont).measurable.comp
    (measurable_id.prodMap (pair_cont avoid_cont).measurable)
  change ((A.toMeasure.prod B.toMeasure).prod (coupled μ ν)).map doJoin =
    A.toMeasure.prod (extend B μ ν).toMeasure
  rw [he,← Measure.map_id (μ := A.toMeasure),Measure.map_prod_map _ _ measurable_id hg,
    Measure.map_id]
  have hh := measurePreserving_prodAssoc A.toMeasure B.toMeasure (coupled μ ν)
  rw [← hh.map_eq,Measure.map_map (measurable_id.prodMap hg) hh.measurable]
  rfl

variable {ρ : Law} {μ ν : ChannelLaw} {d : ℝ}

theorem average_append (hr : Regular ρ) (hm : Calibrated ρ μ) (hn : Calibrated ρ ν) (d : ℝ) :
    Integrable (appendFee μ ν) (stars d μ) ∧
    fee (armPair d μ) (added d μ ν) = ∫ p, appendFee μ ν p ∂stars d μ := by
  have ha := hm.arm d
  have hb := ha.push (hm.push hn avoid_cont avoid_affine) mult_cont mult_affine
  have hi := (fees_integrable (ha.safe (hr.safe_arm d))
    (hb.safe ((hr.safe_arm d).mult_push hr.avoid_safe))).1
  have hj : Integrable (fun p => logCost (like p))
      (((stars d μ).prod (coupled μ ν)).map doJoin) := by
    rw [stars,joined_measure]; exact hi
  have hf : Measurable (fun p => logCost (like p)) := continuous_mul_log.measurable.comp like_meas
  have hk := (integrable_map_measure hf.aestronglyMeasurable join_meas.aemeasurable).mp hj
  refine ⟨hk.integral_prod_left,?_⟩
  rw [fee,added,← joined_measure,integral_map join_meas.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod _ hk
end Response.SAT
