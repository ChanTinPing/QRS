module

public import SATEnergyWholePalmGoal
@[expose] public section

/-! A single supported tag at almost every point of either output
law. No measurable choice of a decoder is needed. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Filter
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge Reveal
variable {d : ℕ} {Γ : SignedReports d}

theorem supported_live (hb : CountableFixed d Γ) (s : Bool) :
    ∀ᵐ q ∂(Γ s : Measure (Q d)), ∀ a : L d, gives a q → signedActualEdgeLaw d {a} ≠ 0 := by
  apply ae_all_iff.mpr
  intro a
  by_cases he : signedActualEdgeLaw d {a} = 0
  · have hm := ENNReal.continuous_coe.measurable.comp (compactPosteriorCoeff a).continuous.measurable
    have hz := (lintegral_eq_zero_iff hm).mp ((hb.bary s a).trans he)
    filter_upwards [hz] with q hq hq'
    exact False.elim (hq' (ENNReal.coe_eq_zero.mp hq))
  · exact ae_of_all _ fun _ _ => he

theorem knows_tag (hb : CountableBayes d Γ) (s : Bool) :
    Knows Γ s (fun a b => tag s a = tag s b) := by
  intro a ha b
  cases s
  · have h := ae_all_iff.mpr (fun i => (knows_halves hb i).1 a ha b)
    filter_upwards [h] with q hq hg
    exact Prod.ext (hq 0 hg).1 (funext fun i => (hq i hg).2)
  · have h := ae_all_iff.mpr (fun i => (knows_halves hb i).2 a ha b)
    filter_upwards [h] with q hq hg
    exact funext fun i => hq i hg

theorem one_tag (hb : CountableBayes d Γ) (s : Bool) :
    ∀ᵐ q ∂(Γ s : Measure (Q d)), ∀ a b, gives a q → gives b q → tag s a = tag s b := by
  refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ?_
  by_cases h : signedActualEdgeLaw d {a} = 0
  · filter_upwards [supported_live hb.fixed s] with q hq ha
    exact False.elim (hq a ha h)
  have H := knows_tag hb s a h b
  have hm := ENNReal.continuous_coe.measurable.comp (compactPosteriorCoeff a).continuous.measurable
  unfold posteriorPortTilt at H
  have HH := (ae_withDensity_iff (show Measurable (fun q => (compactPosteriorCoeff a q : ℝ≥0∞) / posteriorBarycentre (Γ s : Measure (Q d)) a) from hm.div measurable_const)).mp H
  filter_upwards [HH] with q hq ha hb'
  refine hq ?_ hb'
  rw [hb.fixed.bary]
  let _ := portProb d
  rw [div_eq_mul_inv]
  exact mul_ne_zero (fun e => ha (ENNReal.coe_eq_zero.mp e)) (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))

theorem one_tag_pi (hb : CountableBayes d Γ) (s : Bool) (n : ℕ) :
    ∀ᵐ q ∂Measure.pi (fun _ : Fin n => (Γ s : Measure (Q d))),
      ∀ a b : Fin n → L d, (∀ i, gives (a i) (q i)) → (∀ i, gives (b i) (q i)) →
      (fun i => tag s (a i)) = fun i => tag s (b i) := by
  have h (i : Fin n) := (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin n => (Γ s : Measure (Q d))) (i:=i)).eventually (one_tag hb s)
  filter_upwards [ae_all_iff.mpr h] with q hq a b ha hb'
  exact funext fun i => hq i _ _ (ha i) (hb' i)

#print axioms one_tag
#print axioms one_tag_pi
end Response.SATModel.ReverseReport.Cavity
