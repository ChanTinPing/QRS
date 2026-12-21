module

public import Response.SAT.Stable
public import Response.SAT.PairWt
@[expose] public section
open MeasureTheory
noncomputable section
namespace Response.SAT.End
open Observation
open ER (UnitInterval Law)
variable {ρ : Law} {μ ν : ChannelLaw} {d : ℝ}

theorem bit_moment (hb : ∀ᵐ p ∂μ.toMeasure, bit p.2.val) (s t : ℕ) :
    mixed μ (s+1) t = mixed μ 1 t := by
  apply integral_congr_ae
  filter_upwards [hb] with p hp
  rcases hp with hp|hp <;> simp [mono,hp]

theorem full_reveals (ρ : Law) : Shape.Revealing (full ρ) :=
  fun i t => bit_moment (full_bit ρ) (i+1) t

theorem full_fixed (hr : Regular ρ) (hs : scalar d ρ = ρ) :
    full ρ = transform d (full ρ) := by
  have hm := full_cal ρ
  have hn := admissible hr hs hm
  apply mixed_ext
  intro s t
  cases s with
  | zero =>
    have hc : Continuous (fun x : UnitInterval => x.val^t) := by fun_prop
    simpa [mixed,mono] using (hm _ hc).1.trans (hn _ hc).1.symm
  | succ s =>
    rw [bit_moment (full_bit ρ),bit_moment (binary.update (full_bit ρ) d),
      Shape.mean hm,Shape.mean hn]

theorem diag_moment (hm : Calibrated ρ μ) (he : ∀ᵐ p ∂μ.toMeasure, p.2.val = p.1.val)
    (s t : ℕ) : mixed μ s t = Shape.prior ρ (s+t) := by
  apply Eq.trans _ (hm (fun x => x.val^(s+t)) (by fun_prop)).1
  apply integral_congr_ae
  filter_upwards [he] with p hp
  simp [mono,hp,pow_add]

theorem blind_fixed (hr : Regular ρ) (hs : scalar d ρ = ρ) :
    blind ρ = transform d (blind ρ) :=
  mixed_ext fun s t => (diag_moment (blind_cal ρ) (blind_eq ρ) s t).trans
    (diag_moment (admissible hr hs (blind_cal ρ)) (diagonal.update (blind_eq ρ) d) s t).symm

theorem unit_cost (x : ℝ) : logCost (x/x) = 0 := by
  by_cases hx : x = 0
  · simp [hx,logCost]
  simp [div_self hx,logCost]

theorem blind_zero (ρ : Law) (d : ℝ) : score d (blind ρ) = 0 := by
  have hh := diagonal.arm (blind_eq ρ) d
  have he : siteEntropy d (blind ρ) = 0 := by
    have hu : ∀ᵐ p ∂stars d (blind ρ), logCost (like p) = 0 := by
      unfold stars coupled
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hh,
        Measure.quasiMeasurePreserving_snd.ae hh] with p hp hq
      change logCost (W p.1.2.val p.2.2.val / W p.1.1.val p.2.1.val) = 0
      rw [hp,hq,unit_cost]
    exact (integral_congr_ae hu).trans (by simp)
  have hf : edge (blind ρ) (blind ρ) (blind ρ) = 0 := by
    have hh := blind_eq ρ
    have hu : ∀ᵐ p ∂product (blind ρ) (blind ρ) (blind ρ), raw (posterior p) (prior p) = 0 := by
      unfold product
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hh,
        Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae hh),
        Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae hh)]
        with p hp hq hr
      unfold raw posterior prior
      rw [hp,hq,hr,unit_cost]
    exact (integral_congr_ae hu).trans (by simp)
  rw [score,he,hf,mul_zero,sub_zero]
end Response.SAT.End


open MeasureTheory Real

namespace Response.SAT.End
open Observation
open ER (Law UnitInterval)
variable {ρ σ : Law} {μ ν : ChannelLaw}

theorem bit_log {v : ℝ} (hv : bit v) (u : ℝ) :
    logCost (v/u) = v*(-log u/u) := by
  rcases hv with rfl|rfl
  · simp [logCost]
  simp [logCost,log_inv,div_eq_mul_inv,mul_comm]

theorem cancel_log (u : ℝ) : u*(-log u/u) = -log u := by
  by_cases hu : u = 0
  · simp [hu]
  field_simp

theorem bit_pair {f : UnitInterval → UnitInterval → UnitInterval}
    (hm : Calibrated ρ μ) (hn : Calibrated σ ν)
    (hf : Continuous (Function.uncurry f)) (ha : AffinePair f)
    (hb : ∀ᵐ p ∂coupled μ ν, bit (applyVal f (after p))) :
    (∫ p, logCost (applyVal f (after p)/applyVal f (before p)) ∂coupled μ ν) =
    ∫ p, -log (applyVal f p) ∂independent ρ σ := by
  have hh : Measurable (applyVal f) := (continuous_subtypeVal.comp hf).measurable
  have he := projection hm hn hf ha ((hh.log.neg).div hh)
  apply Eq.trans _ (he.trans _)
  · apply integral_congr_ae
    filter_upwards [hb] with p hp
    exact bit_log hp _
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => cancel_log _)

theorem site_full (ρ : Law) (d : ℝ) :
    siteEntropy d (full ρ) = ∫ p, -log (W p.1.val p.2.val)
      ∂independent (armPrior d ρ) (armPrior d ρ) := by
  have ha := (full_cal ρ).arm d
  apply bit_pair ha ha alive_cont alive_affine
  have hb := binary.arm (full_bit ρ) d
  unfold coupled
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb,
    Measure.quasiMeasurePreserving_snd.ae hb] with p hp hq
  change bit (W p.1.2.val p.2.2.val)
  rcases hp with hp|hp <;> rcases hq with hq|hq <;> norm_num [bit,W,hp,hq]

theorem edge_full (ρ : Law) :
    edge (full ρ) (full ρ) (full ρ) = ∫ p : UnitInterval × Input,
      -log (clause p.1.val p.2.1.val p.2.2.val) ∂ρ.toMeasure.prod (independent ρ ρ) := by
  let μ := full ρ
  have hm := full_cal ρ
  have hn := hm.push hm mult_cont mult_affine
  have hb := full_bit ρ
  have hc := binary.push mult_cont binary.prod hb hb
  have hh : ∀ᵐ p ∂coupled μ (pushPair mult_cont μ μ), bit (applyVal avoid (after p)) :=
    ((Measure.quasiMeasurePreserving_fst.ae hb).and
      (Measure.quasiMeasurePreserving_snd.ae hc)).mono (fun p h => binary.warn _ _ h.1 h.2)
  have he := bit_pair hm hn avoid_cont avoid_affine hh
  have h₁ : coupled μ (pushPair mult_cont μ μ) =
      (product μ μ μ).map (Prod.map id (pairWith mult)) := by
    change μ.toMeasure.prod ((coupled μ μ).map (pairWith mult)) = (μ.toMeasure.prod (coupled μ μ)).map _
    rw [← Measure.map_prod_map _ _ measurable_id (pair_cont mult_cont).measurable,Measure.map_id]
  have h₂ : independent ρ (pushScalar mult_cont ρ ρ) =
      (ρ.toMeasure.prod (independent ρ ρ)).map (Prod.map id (Function.uncurry mult)) := by
    rw [← Measure.map_prod_map _ _ measurable_id mult_cont.measurable,Measure.map_id]
    rfl
  have hf : Measurable (applyVal avoid) := (continuous_subtypeVal.comp avoid_cont).measurable
  have hg : Measurable (fun p => logCost (applyVal avoid (after p)/applyVal avoid (before p))) :=
    continuous_mul_log.measurable.comp ((hf.comp (by unfold after; fun_prop)).div
      (hf.comp (by unfold before; fun_prop)))
  change (∫ p, logCost (applyVal avoid (after p)/applyVal avoid (before p)) ∂coupled μ (pushPair mult_cont μ μ)) = _ at he
  rw [h₁,h₂,integral_map_of_stronglyMeasurable
    (measurable_id.prodMap (pair_cont mult_cont).measurable) hg.stronglyMeasurable,
    integral_map_of_stronglyMeasurable (measurable_id.prodMap mult_cont.measurable)
      (show Measurable (fun p => -log (applyVal avoid p)) from hf.log.neg).stronglyMeasurable] at he
  apply he.trans
  apply integral_congr_ae
  filter_upwards with p
  change -log (1-p.1.val*(p.2.1.val*p.2.2.val)) = _
  rw [← mul_assoc]
  rfl
end Response.SAT.End
