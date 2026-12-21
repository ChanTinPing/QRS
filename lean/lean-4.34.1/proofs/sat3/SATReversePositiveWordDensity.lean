module

public import SATReverseIndependentSlotLikelihood
public import SATReverseCountablePosteriorPortTilt
@[expose] public section

/-! Specialization to the true size-biased fixed reports. For one word
the original independent report experiment has exactly the factor
∏_i q_i(s_i)/p_i(s_i) relative to the independent reference draws.
The outer word frequency is deliberately not absorbed into a port. -/
noncomputable section
open scoped Classical ENNReal NNReal BigOperators
open Set Filter Finset MeasureTheory
namespace Response.SATModel.ReverseReport

variable {D J : Type*} [Fintype D] [Countable J]

def posteriorWordSlotLikelihood (Γ : D→ProbabilityMeasure (CompactPosterior J))
    (letter : D→J) (d : D) (q : CompactPosterior J) : ℝ :=
  (compactPosteriorCoeff (letter d) q : ℝ)/(posteriorBarycentre (Γ d : Measure _) (letter d)).toReal

theorem positiveWord_independent_report_density
    (Γ : D→ProbabilityMeasure (CompactPosterior J)) (letter : D→J)
    (hLive : ∀ d,posteriorBarycentre (Γ d : Measure _) (letter d)≠0) :
    Measure.pi (fun d=>posteriorPortTilt (Γ d : Measure _) (letter d)) =
      (Measure.pi (fun d=>(Γ d : Measure _))).withDensity
        (fun q=>ENNReal.ofReal (∏ d,posteriorWordSlotLikelihood Γ letter d (q d))) := by
  let m := fun d=>(Γ d : Measure (CompactPosterior J))
  let G := posteriorWordSlotLikelihood Γ letter
  let _ : ∀ d,SigmaFinite (m d) := fun d=>by unfold m; infer_instance
  have hTop (d : D) : posteriorBarycentre (m d) (letter d)≠∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (posteriorBarycentre_le_one _ _)
  have hp (d : D) : 0<(posteriorBarycentre (m d) (letter d)).toReal :=
    ENNReal.toReal_pos (hLive d) (hTop d)
  have hPos (d : D) (q : CompactPosterior J) : 0≤G d q := by
    exact div_nonneg (NNReal.coe_nonneg _) (hp d).le
  have hB (d : D) (q : CompactPosterior J) : (compactPosteriorCoeff (letter d) q : ℝ)≤1 := by
    change (Real.toNNReal (q.val (letter d) : ℝ) : ℝ)≤1
    rw [Real.coe_toNNReal _ (q.val (letter d)).2.1]
    exact (q.val (letter d)).2.2
  have hInt (d : D) : Integrable (G d) (m d) := by
    have hm : Measurable (G d) :=
      (NNReal.continuous_coe.measurable.comp (compactPosteriorCoeff (letter d)).continuous.measurable).div
        measurable_const
    apply (integrable_const (1/(posteriorBarycentre (m d) (letter d)).toReal)).mono'
      hm.aestronglyMeasurable
    refine Eventually.of_forall fun q=>?_
    rw [Real.norm_of_nonneg (hPos d q)]
    exact div_le_div_of_nonneg_right (hB d q) (hp d).le
  have hEq (d : D) : posteriorPortTilt (m d) (letter d) =
      (m d).withDensity (fun q=>ENNReal.ofReal (G d q)) := by
    unfold posteriorPortTilt
    congr 1
    funext q
    change (compactPosteriorCoeff (letter d) q : ℝ≥0∞)/(posteriorBarycentre (m d) (letter d)) =
      ENNReal.ofReal ((compactPosteriorCoeff (letter d) q : ℝ)/(posteriorBarycentre (m d) (letter d)).toReal)
    rw [ENNReal.ofReal_div_of_pos (hp d), ENNReal.ofReal_toReal (hTop d)]
    simp only [ENNReal.ofReal_coe_nnreal]
  change Measure.pi (fun d=>posteriorPortTilt (m d) (letter d)) =
    (Measure.pi m).withDensity (fun q=>ENNReal.ofReal (∏ d,G d (q d)))
  simp_rw [hEq]
  exact pi_withDensity_actual_independent m G hInt hPos

#print axioms positiveWord_independent_report_density
end Response.SATModel.ReverseReport

