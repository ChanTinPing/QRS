module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
@[expose] public section

/-! The actual compatibility normalizer can be small.  After calibrating
the numerator under the genuine conditional input law, one integrated
log-tail of that same normalizer dominates a uniform fee truncation,
independently of the posterior channel or record alphabet. -/
noncomputable section
open Set MeasureTheory Real Filter

namespace Response.SATModel.ReverseReport

def densityEntropy (x : ℝ) : ℝ := x*Real.log x-x+1

theorem densityEntropy_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ densityEntropy x := by
  unfold densityEntropy
  linarith only [Real.self_sub_one_le_mul_log hx]

theorem clippedEntropy_continuous (ε : ℝ) (hε : 0 < ε) :
    Continuous (fun q : ℝ × ℝ => densityEntropy (q.1 / max q.2 ε)) := by
  have h : Continuous (fun q : ℝ × ℝ => q.1 / max q.2 ε) :=
    continuous_fst.div (continuous_snd.max continuous_const)
      (fun q => ne_of_gt (hε.trans_le (le_max_right _ _)))
  unfold densityEntropy
  exact ((Real.continuous_mul_log.comp h).sub h).add continuous_const

theorem densityEntropy_common_upper {x w : ℝ} (hx : 0 ≤ x) (_hw : w ∈ Ioc 0 1)
    (hcap : x ≤ 1/w) :
    densityEntropy x ≤ 1+x*(-Real.log w) := by
  by_cases h : x=0
  · simp [h,densityEntropy]
  have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
  have hc := Real.log_le_log hp hcap
  rw [one_div,Real.log_inv] at hc
  have hi := mul_le_mul_of_nonneg_left hc hx
  unfold densityEntropy
  linarith only [hi,hx]

theorem clamped_densityEntropy_comparison {v w ε : ℝ}
    (hv : v ∈ Icc 0 1) (hw : w ∈ Ioc 0 1) :
    |densityEntropy (v/w)-densityEntropy (v/max w ε)| ≤
      if w<ε then 1+(v/w)*(-Real.log w) else 0 := by
  by_cases h : w<ε
  · rw [ite_eq_left h]
    have hv1 : 0 ≤ v/w := div_nonneg hv.1 hw.1.le
    have hv2 : 0 ≤ v/max w ε := div_nonneg hv.1 (hw.1.le.trans (le_max_left _ _))
    have hc : v/w ≤ 1/w := div_le_div_of_nonneg_right hv.2 hw.1.le
    have hc' : v/max w ε ≤ v/w :=
      div_le_div_of_nonneg_left hv.1 hw.1 (le_max_left _ _)
    have hC := densityEntropy_common_upper hv1 hw hc
    have hC' := (densityEntropy_common_upper hv2 hw (hc'.trans hc)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc'
        (neg_nonneg.mpr (Real.log_nonpos hw.1.le hw.2))))
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (densityEntropy_nonneg hv2)).trans hC,
      (sub_le_self _ (densityEntropy_nonneg hv1)).trans hC'⟩
  · rw [ite_eq_right h,max_eq_left (le_of_not_gt h),sub_self,abs_zero]

/-- Uniformly for all normalized conditional input experiments, clipping
the compatibility denominator loses only the original prior's log-tail.
Because the score is centered by -x+1, the result is well defined at
zero readouts and the unclipped value agrees with mean-one x log x. -/
theorem clamped_densityEntropy_conditional {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ]
    {v : A → ℝ} (hm : Measurable v) {w ε : ℝ}
    (hV : ∀ a,v a ∈ Icc 0 1) (hw : w ∈ Ioc 0 1)
    (hcal : (∫ a,v a ∂μ)=w) :
    |(∫ a,densityEntropy (v a/w) ∂μ)-(∫ a,densityEntropy (v a/max w ε) ∂μ)| ≤
      if w<ε then 1-Real.log w else 0 := by
  by_cases h : w<ε
  · rw [ite_eq_left h]
    have hv : Integrable v μ :=
      (integrable_const 1).mono' hm.aestronglyMeasurable
        (Eventually.of_forall fun a => by rw [Real.norm_eq_abs,abs_of_nonneg (hV a).1]; exact (hV a).2)
    have hB (z : ℝ) (hz : w≤z) : Integrable (fun a => densityEntropy (v a/z)) μ := by
      have hz0 : 0 < z := hw.1.trans_le hz
      have hm' : Measurable (fun a => densityEntropy (v a/z)) := by
        unfold densityEntropy
        exact (Real.continuous_mul_log.measurable.comp (hm.div measurable_const)).sub
          (hm.div measurable_const) |>.add measurable_const
      refine (integrable_const (1+(1/w)*(-Real.log w))).mono' hm'.aestronglyMeasurable
        (Eventually.of_forall fun a => ?_)
      have hL : v a/z ≤ 1/w :=
        (div_le_div_of_nonneg_left (hV a).1 hw.1 hz).trans
          (div_le_div_of_nonneg_right (hV a).2 hw.1.le)
      have h0 : 0 ≤ v a/z := div_nonneg (hV a).1 hz0.le
      rw [Real.norm_eq_abs,abs_of_nonneg (densityEntropy_nonneg h0)]
      exact (densityEntropy_common_upper h0 hw hL).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hL
          (neg_nonneg.mpr (Real.log_nonpos hw.1.le hw.2))))
    have hE : Integrable (fun a => 1+(v a/w)*(-Real.log w)) μ :=
      (integrable_const 1).add ((hv.div_const _).mul_const _)
    rw [← integral_sub (hB w le_rfl) (hB (max w ε) (le_max_left _ _))]
    have hI : ∫ a, (1+(v a/w)*(-Real.log w)) ∂μ = 1-Real.log w := by
      rw [integral_add (integrable_const _) ((hv.div_const _).mul_const _),
        integral_const,integral_mul_const,integral_div,hcal,div_self hw.1.ne']
      simp
      ring
    calc
      _ ≤ ∫ a, |densityEntropy (v a/w)-densityEntropy (v a/max w ε)| ∂μ :=
        abs_integral_le_integral_abs
      _ ≤ ∫ a, (1+(v a/w)*(-Real.log w)) ∂μ :=
        integral_mono ((hB w le_rfl).sub (hB (max w ε) (le_max_left _ _))).abs hE
          (fun a => by simpa [h] using (clamped_densityEntropy_comparison (hV a) hw (ε:=ε)))
      _ = _ := hI
  · rw [ite_eq_right h,max_eq_left (le_of_not_gt h),sub_self,abs_zero]

#print axioms clippedEntropy_continuous
#print axioms clamped_densityEntropy_conditional
end Response.SATModel.ReverseReport
