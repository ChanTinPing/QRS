module

public import SATReverseWitnessRecursion
public import SATReverseMarkedWeight
@[expose] public section

/-! The actual reverse-bit WT norms. Each is a function of only
the forward scalar. Both can have a pole at one. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Response.SATModel.CensusReturn Filter Set
namespace Response.SATModel.ReverseReport

variable {d m n : ℕ} {Γ : SignedReports d}

open NorthRoundState

def variableTest (x : ℝ) := northWitnessEval x

def insertedMean (y : ℝ) := ∫ s,insertedWeight bareRound s y ∂wholeBareLaw
def clauseTest (y : ℝ) := insertedMean y / (1-y)

theorem variableTest_meas : Measurable variableTest := by
  unfold variableTest northWitnessEval
  exact Measurable.tsum (fun n=>measurable_const.mul (measurable_id.pow_const n))

theorem insertedMean_meas : Measurable insertedMean := by
  have hm : Measurable (fun p : ℝ × WholeHalf=>insertedWeight bareRound p.2 p.1) :=
    by simpa only [Function.comp_def,Prod.fst_swap,Prod.snd_swap] using
      ((insertedWeight_measurable bareRound).comp (measurable_swap (α := ℝ) (β := WholeHalf)))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem clauseTest_meas : Measurable clauseTest :=
  insertedMean_meas.div (measurable_const.sub measurable_id)

theorem insertedMean_range {y : ℝ} (h : y ∈ Ico 0 1) : insertedMean y ∈ Icc 0 1 := by
  have hm : Measurable (fun s=>insertedWeight bareRound s y) :=
    by simpa only [Function.comp_def,id_eq] using
      ((insertedWeight_measurable bareRound).comp ((measurable_id (α := WholeHalf)).prodMk (measurable_const (a := y))))
  have hh := fun s=>insertedWeight_range bareRound s h
  exact ⟨integral_nonneg fun s=>(hh s).1, (integral_mono (integrable_unit_variable
    wholeBareLaw hm hh) (integrable_const 1) (fun s=>(hh s).2)).trans_eq (by simp)⟩

theorem clauseTest_range {y : ℝ} (h : y ∈ Ico 0 1) : clauseTest y ∈ Icc 0 ((1-y)⁻¹) := by
  rw [clauseTest,div_eq_mul_inv]
  have hp := inv_nonneg.mpr (sub_nonneg.mpr h.2.le)
  exact ⟨mul_nonneg (insertedMean_range h).1 hp,
    mul_le_of_le_one_left hp (insertedMean_range h).2⟩

theorem vTest_integrable : Integrable (fun x=>variableTest (variableFieldLive x))
    variableCavityRecordLaw := by
  have hi : Integrable variableFieldInv variableCavityRecordLaw := by
    simpa only [pow_one,variableFieldInv,Function.comp_def] using variableInterior_moment 1
  have hm : Measurable variableFieldLive :=
    measurable_subtypeVal.comp (interiorized_measurable variableFieldVal_measurable)
  apply hi.mono' (variableTest_meas.comp hm).aestronglyMeasurable
  exact .of_forall fun p=>by
    have h := northWitnessEval_range (interiorized variableFieldVal p).property
    change ‖northWitnessEval (interiorized variableFieldVal p).val‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans h.1)]
    exact h.2

theorem cTest_integrable : Integrable (fun x=>clauseTest (clauseFieldLive x))
    clauseCavityRecordLaw := by
  have hi : Integrable clauseFieldInv clauseCavityRecordLaw := by
    simpa only [pow_one,clauseFieldInv,Function.comp_def] using clauseInterior_moment 1
  have hm : Measurable clauseFieldLive :=
    measurable_subtypeVal.comp (interiorized_measurable clauseFieldVal_measurable)
  apply hi.mono' (clauseTest_meas.comp hm).aestronglyMeasurable
  exact .of_forall fun p=>by
    have h := clauseTest_range (interiorized clauseFieldVal p).property
    change ‖clauseTest (interiorized clauseFieldVal p).val‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2

#print axioms vTest_integrable
#print axioms cTest_integrable
end Response.SATModel.ReverseReport
