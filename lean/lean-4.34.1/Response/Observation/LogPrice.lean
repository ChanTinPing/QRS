module

public import Response.Observation.Major
@[expose] public section

/-!
# A log-price expansion from a calibrated rejection query

Here `u` and `z` are respectively prior and posterior rejection probabilities.
The unexpanded likelihood term and the full-revelation deficit add to the
same tilted prior price, even at a dead posterior. No inverse moment is required.
-/

open MeasureTheory Real
noncomputable section
namespace Response.Observation

def liveRatio (z u : ℝ) := (1-z)/(1-u)
def priceGap (z u : ℝ) := -logCost (1-z)/(1-u)
def gapItem (i : ℕ × ℕ) (z u : ℝ) :=
  coeff i.1 * (z-z^(i.1+2)) * u^i.2

theorem gap_series {z u : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Ico (0:ℝ) 1) :
    HasSum (fun i => gapItem i z u) (priceGap z u) := by
  have one := adjusted_series (z := 1) (by simp) hu
  convert (one.mul_left z).sub (adjusted_series hz hu) using 1
  · funext i
    simp only [gapItem,point,one_pow]
    ring
  · simp [adjusted,priceGap,logCost,div_eq_mul_inv]
    ring

theorem gap_nonneg (i : ℕ × ℕ) {z u : ℝ}
    (hz : z ∈ Set.Icc (0:ℝ) 1) (hu : 0 ≤ u) : 0 ≤ gapItem i z u := by
  have h : 0 ≤ z-z^(i.1+2) := sub_nonneg.mpr (by
    rw [pow_succ]
    exact (mul_le_of_le_one_left hz.1 (pow_le_one₀ hz.1 hz.2)))
  unfold gapItem coeff
  positivity

theorem gap_split {z u : ℝ} (hu : u < 1) :
    priceGap z u = liveRatio z u * (-log (1-u)) - logCost (liveRatio z u) := by
  have hp : 0 < 1-u := sub_pos.mpr hu
  have h := log_split (liveRatio z u) (1-u)
  rw [show liveRatio z u * (1-u) = 1-z from div_mul_cancel₀ _ hp.ne'] at h
  unfold priceGap
  rw [h]
  unfold logCost
  field_simp
  ring

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z u : X → ℝ}

/-- A calibration test on prior observables. The condition is automatic if
    the conditional mean of the posterior rejection given its prior is that prior. -/
def FairGate (μ : Measure X) (z u : X → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Measurable f →
    (∫ w, (1-z w) * f (u w) ∂μ) = ∫ w, (1-u w) * f (u w) ∂μ

/-- The test works for unbounded integrable observables: apply it to 1+|f|,
    whose integral cannot vanish under the undefined-integral convention. -/
theorem FairGate.tilt (hc : FairGate μ z u) (hz : Measurable z) (hu : Measurable u)
    (ha : ∀ᵐ w ∂μ, z w ∈ Set.Icc (0:ℝ) 1 ∧ u w ∈ Set.Ico (0:ℝ) 1)
    (f : ℝ → ℝ) (hf : Measurable f) (hi : Integrable (fun w => f (u w)) μ) :
    Integrable (fun w => liveRatio (z w) (u w) * f (u w)) μ ∧
    (∫ w, liveRatio (z w) (u w) * f (u w) ∂μ) = ∫ w, f (u w) ∂μ := by
  have ht (g : ℝ → ℝ) (hg : Measurable g) :
      (∫ w, liveRatio (z w) (u w) * g (u w) ∂μ) = ∫ w, g (u w) ∂μ := by
    have he := hc (fun x => g x / (1-x)) (by fun_prop)
    refine Eq.trans ?_ (he.trans ?_)
    · apply integral_congr_ae
      filter_upwards with w
      simp only [liveRatio,div_eq_mul_inv]
      ring
    apply integral_congr_ae
    filter_upwards [ha] with w hw
    exact mul_div_cancel₀ _ (sub_pos.mpr hw.2.2).ne'
  refine ⟨?_,ht f hf⟩
  have hy := ht (fun x => 1+|f x|) (by fun_prop)
  have hh : 0 < ∫ w, liveRatio (z w) (u w) * (1+|f (u w)|) ∂μ := by
    rw [hy,integral_add (integrable_const _) hi.abs,integral_const]
    simp only [probReal_univ,one_smul]
    exact add_pos_of_pos_of_nonneg one_pos (integral_nonneg fun _ => abs_nonneg _)
  have hgood : Integrable (fun w => liveRatio (z w) (u w)*(1+|f (u w)|)) μ := by
    by_contra h
    exact hh.ne' (integral_undef h)
  apply hgood.mono'
  · exact (show Measurable (fun w => liveRatio (z w) (u w) * f (u w)) by
      unfold liveRatio; fun_prop).aestronglyMeasurable
  filter_upwards [ha] with w hw
  have hn : 0 ≤ liveRatio (z w) (u w) :=
    div_nonneg (sub_nonneg.mpr hw.1.2) (sub_nonneg.mpr hw.2.2.le)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hn

/-- The entropy difference from full disclosure is a positive series.
    The sole prior budget, beyond calibration, is a logarithmic moment. -/
theorem log_price (hz : Measurable z) (hu : Measurable u)
    (ha : ∀ᵐ w ∂μ, z w ∈ Set.Icc (0:ℝ) 1 ∧ u w ∈ Set.Ico (0:ℝ) 1)
    (hc : FairGate μ z u)
    (hp : Integrable (fun w => -log (1-u w)) μ) :
    Integrable (fun w => logCost (liveRatio (z w) (u w))) μ ∧
    HasSum (fun i => ∫ w, gapItem i (z w) (u w) ∂μ)
      ((∫ w, -log (1-u w) ∂μ) - ∫ w, logCost (liveRatio (z w) (u w)) ∂μ) := by
  obtain ⟨hi,he⟩ := hc.tilt hz hu ha (fun x => -log (1-x)) (by fun_prop) hp
  have hs : ∀ᵐ w ∂μ, HasSum (fun i => gapItem i (z w) (u w)) (priceGap (z w) (u w)) :=
    ha.mono fun _ hw => gap_series hw.1 hw.2
  have hg : Integrable (fun w => priceGap (z w) (u w)) μ := by
    apply (hi.add (integrable_const (1:ℝ))).mono'
    · exact (show Measurable (fun w => priceGap (z w) (u w)) by
        unfold priceGap logCost; fun_prop).aestronglyMeasurable
    filter_upwards [ha,hs] with w hw hw'
    have h0 : 0 ≤ priceGap (z w) (u w) := hw'.nonneg (fun i => gap_nonneg i hw.1 hw.2.1)
    rw [Real.norm_of_nonneg h0,gap_split hw.2.2]
    have hn : 0 ≤ liveRatio (z w) (u w) :=
      div_nonneg (sub_nonneg.mpr hw.1.2) (sub_nonneg.mpr hw.2.2.le)
    unfold logCost
    simp only [Pi.add_apply]
    linarith [Real.self_sub_one_le_mul_log hn]
  have hh : (fun w => logCost (liveRatio (z w) (u w))) =ᵐ[μ]
      fun w => liveRatio (z w) (u w) * (-log (1-u w)) - priceGap (z w) (u w) := by
    filter_upwards [ha] with w hw
    rw [gap_split hw.2.2,sub_sub_cancel]
  refine ⟨(hi.sub hg).congr hh.symm, ?_⟩
  rw [integral_congr_ae hh,integral_sub hi hg,he,sub_sub_cancel]
  apply hasSum_integral_of_dominated_convergence (fun i w => gapItem i (z w) (u w))
  · intro i
    unfold gapItem
    fun_prop
  · intro i
    filter_upwards [ha] with w hw
    exact (Real.norm_of_nonneg (gap_nonneg i hw.1 hw.2.1)).le
  · exact hs.mono fun _ h => h.summable
  · exact hg.congr (hs.mono fun _ h => h.tsum_eq.symm)
  exact hs
end Response.Observation
#print axioms Response.Observation.FairGate.tilt
#print axioms Response.Observation.log_price
