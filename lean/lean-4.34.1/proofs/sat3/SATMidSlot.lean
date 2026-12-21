module

public import SATMidTilt
@[expose] public section

/-! The series fee from an inserted clause is the mixed moment edge kernel. -/

open MeasureTheory Real
noncomputable section
namespace Response.SATSign.Middle
open ER (Law)
open SAT
open Observation

variable {ρ σ τ : Law} {μ ν A B : ChannelLaw}

theorem append_mean (hρ : safe ρ) (hσ : safe σ) (hr : Regular τ)
    (ha : Calibrated ρ A) (hb : Calibrated σ B) (hm : Calibrated τ μ) :
    Integrable (appendFee μ μ) (coupled A B) ∧
    fee A (extend B μ μ) = ∫ p, appendFee μ μ p ∂coupled A B := by
  have h := hb.push (hm.push hm avoid_cont avoid_affine) mult_cont mult_affine
  have hi := (fees_integrable (ha.safe hρ) (h.safe (hσ.mult_push hr.avoid_safe))).1
  have hj : Integrable (fun p => logCost (like p))
      (((coupled A B).prod (coupled μ μ)).map doJoin) := by
    rw [joined_measure]; exact hi
  have hf : Measurable (fun p => logCost (like p)) := continuous_mul_log.measurable.comp like_meas
  have hk := (integrable_map_measure hf.aestronglyMeasurable join_meas.aemeasurable).mp hj
  refine ⟨hk.integral_prod_left,?_⟩
  rw [fee,← joined_measure,integral_map join_meas.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod _ hk

theorem edge_insert (hρ : safe ρ) (hσ : safe σ) (hr : Regular τ)
    (ha : Calibrated ρ A) (hb : Calibrated σ B) (hm : Calibrated τ μ)
    (hn : Calibrated τ ν) :
    seriesFee A (extend B ν ν) - seriesFee A (extend B μ μ) =
    edge (output ha hb hρ) ν ν - edge (output ha hb hρ) μ μ := by
  have ht := (output_cal ha hb hρ).interior (base_regular hρ σ)
  obtain ⟨ha',ea⟩ := append_mean hρ hσ hr ha hb hn
  obtain ⟨hb',eb⟩ := append_mean hρ hσ hr ha hb hm
  obtain ⟨hc,ec⟩ := slot_edge ht (hn.interior hr) ν
  obtain ⟨he,ee⟩ := slot_edge ht (hm.interior hr) μ
  have fee_eq : seriesFee A (extend B ν ν) - seriesFee A (extend B μ μ) =
      fee A (extend B ν ν) - fee A (extend B μ μ) := by
    have hh (X : ChannelLaw) (hx : Calibrated τ X) :
        fee A (extend B X X) - seriesFee A (extend B X X) =
        baseline ρ (pushScalar mult_cont σ (pushScalar avoid_cont τ τ)) :=
      fee_offset ha (hb.push (hx.push hx avoid_cont avoid_affine)
        mult_cont mult_affine) hρ (hσ.mult_push hr.avoid_safe)
    linarith only [hh μ hm,hh ν hn]
  rw [fee_eq,ea,eb,← ec,← ee,← integral_sub ha' hb',← integral_sub hc he,
    output_mean ha hb hρ (show Measurable (fun r => slot ν ν r - slot μ μ r)
      from (slot_meas ν ν).sub (slot_meas μ μ))]
  apply integral_congr_ae
  have hx : ∀ᵐ p ∂coupled A B, 0 < p.1.1.val :=
    Measure.quasiMeasurePreserving_fst.ae (ha.safe hρ).1
  filter_upwards [hx] with p hp
  simp only [appendFee,slot,joined]
  exact insert_diff _ _ _ (fresh_cont _ (report_lt p hp))
    ((fresh_mean hn hn _).trans (fresh_mean hm hm _).symm)

theorem edge_pair_sum {ξ : ChannelLaw} (ht : Interior ξ) (hr : Regular τ)
    (hm : Calibrated τ μ) (hn : Calibrated τ ν) :
    HasSum (fun i : ℕ × ℕ => coeff i.1 * mixed ξ (i.1+2) i.2 *
      (mixed ν (i.1+2) i.2 ^ 2 - mixed μ (i.1+2) i.2 ^ 2))
      (edge ξ ν ν - edge ξ μ μ) := by
  have hh : offsetEdge ξ ν ν = offsetEdge ξ μ μ := by
    have h (U V : ChannelLaw) (hu : Interior U) (hv : Interior V) :
        offsetEdge U V ν = offsetEdge U V μ :=
      (correction hu hv hn).trans (correction hu hv hm).symm
    rw [h ξ ν ht (hn.interior hr),offset_cycle ξ ν μ,
      h μ ξ (hm.interior hr) ht,← offset_cycle ξ μ μ]
  unfold offsetEdge at hh
  rw [show edge ξ ν ν - edge ξ μ μ = adjustedEdge ξ ν ν - adjustedEdge ξ μ μ by linarith only [hh]]
  apply ((triple_sum ht ν ν).sub (triple_sum ht μ μ)).congr_fun
  intro i
  ring

theorem slot_sum (hρ : safe ρ) (hσ : safe σ) (hr : Regular τ)
    (ha : Calibrated ρ A) (hb : Calibrated σ B) (hm : Calibrated τ μ)
    (hn : Calibrated τ ν) :
    HasSum (fun i : ℕ × ℕ => coeff i.1 * mixed (output ha hb hρ) (i.1+2) i.2 *
      (mixed ν (i.1+2) i.2 ^ 2 - mixed μ (i.1+2) i.2 ^ 2))
      (seriesFee A (extend B ν ν) - seriesFee A (extend B μ μ)) := by
  rw [edge_insert hρ hσ hr ha hb hm hn]
  exact edge_pair_sum ((output_cal ha hb hρ).interior (base_regular hρ σ)) hr hm hn

end Response.SATSign.Middle
