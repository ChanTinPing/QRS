module

public import SATReverseFixedReportPair
@[expose] public section

/-! Read the actual countable bare shape; matched completions are
calibrated in the original whole-half law. No input coupling or
conditional independence is assumed by the application. -/
noncomputable section
open scoped Classical ENNReal Topology
open Set MeasureTheory Filter ProbabilityTheory Response.ER Response.SAT
open Response.SATModel Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def actualShapeReport (n : ℕ) (p : WholeHalf) : BareShape n := readBareShape n (p n)

theorem actualShapeReport_measurable (n : ℕ) : Measurable (actualShapeReport n) :=
  (readBareShape_measurable n).comp (measurable_pi_apply n)

def actualBareMatched (n : ℕ) : Measure (WholeHalf × WholeHalf) :=
  fixedReportPair wholeBareLaw (actualShapeReport n)

instance actualBareMatched_probability (n : ℕ) : IsProbabilityMeasure (actualBareMatched n) :=
  fixedReportPair_probability _ _ (actualShapeReport_measurable n)

theorem actualBareMatched_same_shape (n : ℕ) :
    ∀ᵐ p ∂actualBareMatched n,wholeShapeField n p.1=wholeShapeField n p.2 := by
  filter_upwards [fixedReportPair_same_report wholeBareLaw (actualShapeReport n)
    (actualShapeReport_measurable n)] with p hp
  exact congrArg (finiteShapeField n) hp

theorem actualBareMatched_gap (n : ℕ) :
    (∫ p,barePairGap p ∂actualBareMatched n) ≤ 2*Real.sqrt ((996/1000:ℝ)^n*(5/2)) :=
  actual_sameShapePair_gap _ (fixedReportPair_fst _ _ (actualShapeReport_measurable n))
    (fixedReportPair_snd _ _ (actualShapeReport_measurable n)) (actualBareMatched_same_shape n)

theorem actualBareMatched_weightedGap
    (w : ℕ → (WholeHalf × WholeHalf) → ℝ) (M : ℝ) (hM : 0≤M)
    (hw : ∀ n,Integrable (w n) (actualBareMatched n))
    (hw2 : ∀ n,Integrable (fun p => (w n p)^2) (actualBareMatched n))
    (hW : ∀ n,∀ᵐ p ∂actualBareMatched n,0≤w n p)
    (hB : ∀ n,(∫ p,(w n p)^2 ∂actualBareMatched n)≤M) :
    Tendsto (fun n => ∫ p,w n p * (barePairGap p)^2 ∂actualBareMatched n) atTop (𝓝 0) :=
  actual_weighted_sameShapePair_vanishes actualBareMatched
    (fun n => fixedReportPair_fst _ _ (actualShapeReport_measurable n))
    (fun n => fixedReportPair_snd _ _ (actualShapeReport_measurable n))
    actualBareMatched_same_shape w M hM hw hw2 hW hB

#print axioms actualBareMatched_gap
#print axioms actualBareMatched_weightedGap
end Response.SATModel.ReverseReport

