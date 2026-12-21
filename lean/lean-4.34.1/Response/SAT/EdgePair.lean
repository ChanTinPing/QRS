module

public import Response.SAT.Optimize
public import Response.SAT.Insert
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Reflection
open ER (Law)
open Observation

variable {ρ : Law} {μ ν ξ : ChannelLaw} {d : ℝ}

theorem insert_pair (hr : Regular ρ) (hm : Calibrated ρ μ) (hn : Calibrated ρ ν) (d : ℝ) :
    Integrable (appendFee ν ν) (stars d μ) ∧
    fee (armPair d μ) (merge (armPair d μ) (hit ν ν)) = ∫ p, appendFee ν ν p ∂stars d μ := by
  have ha := hm.arm d
  have hb := ha.push (hn.push hn avoid_cont avoid_affine) mult_cont mult_affine
  have hi := (fees_integrable (ha.safe (hr.safe_arm d))
    (hb.safe ((hr.safe_arm d).mult_push hr.avoid_safe))).1
  have hj : Integrable (fun p => logCost (like p))
      (((stars d μ).prod (coupled ν ν)).map doJoin) := by
    rw [stars,joined_measure]; exact hi
  have hf : Measurable (fun p => logCost (like p)) := continuous_mul_log.measurable.comp like_meas
  have hk := (integrable_map_measure hf.aestronglyMeasurable join_meas.aemeasurable).mp hj
  refine ⟨hk.integral_prod_left,?_⟩
  rw [fee,show merge (armPair d μ) (hit ν ν) = extend (armPair d μ) ν ν from rfl,
    ← joined_measure,integral_map join_meas.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod _ hk

theorem pair_diff (hr : Regular ρ) (hs : scalar d ρ = ρ)
    (hm : Calibrated ρ μ) (hn : Calibrated ρ ν) (hx : Calibrated ρ ξ) :
    fee (armPair d μ) (merge (armPair d μ) (hit ν ν)) -
      fee (armPair d μ) (merge (armPair d μ) (hit ξ ξ)) =
    edge (transform d μ) ν ν - edge (transform d μ) ξ ξ := by
  have ht := (admissible hr hs hm).interior hr
  obtain ⟨ha,ha'⟩ := insert_pair hr hm hn d
  obtain ⟨hb,hb'⟩ := insert_pair hr hm hx d
  obtain ⟨hc,hc'⟩ := slot_edge ht (hn.interior hr) ν
  obtain ⟨he,he'⟩ := slot_edge ht (hx.interior hr) ξ
  rw [ha',hb',← hc',← he',← integral_sub ha hb,← integral_sub hc he,
    transform_mean hm (hr.positive d) (show Measurable (fun p => slot ν ν p - slot ξ ξ p)
      from (slot_meas ν ν).sub (slot_meas ξ ξ))]
  apply integral_congr_ae
  have hw : ∀ᵐ p ∂stars d μ, 0 < p.1.1.val :=
    Measure.quasiMeasurePreserving_fst.ae ((hm.arm d).safe (hr.safe_arm d)).1
  filter_upwards [hw] with p hp
  simp only [appendFee,slot,joined]
  exact insert_diff _ _ _ (fresh_cont _ (report_lt p hp))
    ((fresh_mean hn hn _).trans (fresh_mean hx hx _).symm)

theorem at_stationary (hr : Regular ρ) (hs : scalar d ρ = ρ)
    (hm : Calibrated ρ μ) (hn : Calibrated ρ ν) (hx : Calibrated ρ ξ) (hu : μ = transform d μ) :
    firstMark d (hit ξ ξ) (hit ν ν) (armPair d μ) =
      2*d*(edge μ ν ν - edge μ ξ ξ) := by
  have hf := pair_diff hr hs hm hn hx
  rw [← hu] at hf
  have hz (Y : ChannelLaw) (hy : Calibrated ρ Y) :=
    fee_offset (hm.arm d) ((hm.arm d).push (hy.push hy avoid_cont avoid_affine) mult_cont
      mult_affine) (hr.safe_arm d) ((hr.safe_arm d).mult_push hr.avoid_safe)
  rw [firstMark,← hf]
  unfold merge hit
  congr 1
  linarith only [hz ν hn,hz ξ hx]
end Response.SAT.Reflection
#print axioms Response.SAT.Reflection.at_stationary
