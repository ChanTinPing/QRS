module

public import SATReverseBoundedClauseTilt
@[expose] public section

noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity

variable {d : ℕ} {Γ : SignedReports d}

def visibleY (d : ℕ) (a : SignedLiteralEdgeReport d) :=
  clauseShapeEstimator d (edgeLastClause d a.2)

theorem visibleY_range (a : SignedLiteralEdgeReport d) :
    visibleY d a ∈ Icc 0 1 := clauseShapeEstimator_range _ _

theorem visibleY_point (d : ℕ) (u : Bool) (p : VariableRecord × ClauseRecord) :
    visibleY d (edgePoint d u p) = clauseShapeEstimator d (literalClauseLabel d p.2) := rfl

theorem visibleY_agrees {a b : SignedLiteralEdgeReport d} (h : sameForward true a b) :
    visibleY d a = visibleY d b :=
  congrArg (clauseShapeEstimator d) (show edgeLastClause d a.2=edgeLastClause d b.2 from h)

def keepTilt (d : ℕ) (a : SignedLiteralEdgeReport d) : ℝ :=
  if a.2.2.1 then 0 else (keepMean (visibleY d a))⁻¹

theorem keepTilt_bound (a : SignedLiteralEdgeReport d) : keepTilt d a ∈ Icc 0 baseMiss⁻¹ := by
  have ha := (keepMean_range (visibleY_range a)).1
  unfold keepTilt
  split
  · exact ⟨le_rfl,inv_nonneg.mpr baseMiss_pos.le⟩
  · refine ⟨inv_nonneg.mpr (baseMiss_pos.le.trans ha),?_⟩
    simpa only [one_div] using one_div_le_one_div_of_le baseMiss_pos ha

def residual (d : ℕ) (p : ClauseRecord) :=
  keepMean (clauseFieldVal p) / keepMean (clauseShapeEstimator d (literalClauseLabel d p))

theorem residual_meas (d : ℕ) : Measurable (residual d) :=
  (keepMean_meas.comp clauseFieldVal_measurable).div
    (keepMean_meas.comp ((measurable_of_countable (clauseShapeEstimator d)).comp (literalClauseLabel_measurable d)))

theorem residual_range (d : ℕ) (p : ClauseRecord) : residual d p ∈ Icc 0 baseMiss⁻¹ := by
  have h := keepMean_range (clauseFieldVal_range p)
  have h' := (keepMean_range (clauseShapeEstimator_range d (literalClauseLabel d p))).1
  refine ⟨div_nonneg (baseMiss_pos.le.trans h.1) (baseMiss_pos.le.trans h'),?_⟩
  rw [residual,←one_div]
  exact (div_le_div_of_nonneg_right h.2 (baseMiss_pos.le.trans h')).trans
    (one_div_le_one_div_of_le baseMiss_pos h')

theorem residual_error :
    Tendsto (fun n=> ∫ p,|residual n p-1| ∂clauseCavityRecordLaw) atTop (𝓝 0) := by
  have h := clauseShapeEstimator_tendsto.const_mul (keepLip/baseMiss)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _=> integral_nonneg fun _=>abs_nonneg _) (fun n=>?_)
  let z := fun p=>clauseShapeEstimator n (literalClauseLabel n p)
  have hm : Measurable z :=
    (measurable_of_countable (clauseShapeEstimator n)).comp (literalClauseLabel_measurable n)
  have hi : Integrable (fun p=>|clauseFieldVal p-z p|) clauseCavityRecordLaw :=
    (integrable_const (1:ℝ)).mono'
      (continuous_abs.measurable.comp (clauseFieldVal_measurable.sub hm)).aestronglyMeasurable (.of_forall fun p=>by
        rw [Real.norm_eq_abs,abs_abs]
        have hy := clauseFieldVal_range p
        have hz : z p ∈ Icc 0 1 := clauseShapeEstimator_range _ _
        exact abs_le.mpr ⟨by linarith only [hy.1,hz.2],by linarith only [hy.2,hz.1]⟩)
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (.of_forall fun _=>abs_nonneg _) (hi.const_mul _)
    (.of_forall fun p=>normalized_ratio (clauseFieldVal_range p) (clauseShapeEstimator_range n _))

#print axioms keepTilt_bound
#print axioms residual_error
end Response.SATModel.ReverseReport.Cavity
