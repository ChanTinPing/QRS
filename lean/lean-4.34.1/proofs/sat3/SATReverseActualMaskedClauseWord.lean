module

public import SATReverseActualVisibleTransition
public import SATReverseClauseWordKL
@[expose] public section

/-! Compare the genuine clause continuation with the continuation
whose *sampling law* only sees the masked reverse shape and the
original bit. The read map itself still copies the prescribed
parent label; this is a local cost, not a forgetting theorem. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory Filter ProbabilityTheory InformationTheory
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def maskedClauseContinuation (d : ℕ) (s : Bool) (q : LiteralEdgeReport d)
    (τ : Measure (FieldWindow d)) :=
  let ξ := clauseFixedCavity d (edgeLastClause d q)
  let N := ProbabilityTheory.cond clausePortMarkIntensity (knownClauseEntrySign s)
  let Q := completedTransition ξ (interiorized clauseFieldVal) τ (cutRead d) q.2.1
  (Q.prod N).map (clauseContinuationRead d (knownClauseParent d q))

theorem actual_clause_masked_charge (d : ℕ) (s : Bool) (q : LiteralEdgeReport d)
    (hLive : (wordSocketLaw (actualClauseSignedWordLaw d)) {(s,q)}≠0)
    (τ : Measure (FieldWindow d)) [IsFiniteMeasure τ]
    (hAC : finiteBareCell d (edgeLastVariable d q).1 ≪ τ) :
    let a := edgeLastVariable d q
    let b := edgeLastClause d q
    let ξ := clauseFixedCavity d b
    let X := interiorized clauseFieldVal
    IsProbabilityMeasure (maskedClauseContinuation d s q τ) ∧
      physicalEdgeJoint (variableLabelCell d a ×ˢ clauseLabelCell d b) *
        klDiv (markContinuation (actualClauseSignedWordLaw d) (s,q)) (maskedClauseContinuation d s q τ) ≤
      clauseCavityRecordLaw (clauseLabelCell d b) * actualShapeMass d a.1 *
        reverseRefreshBill ξ X (finiteBareCell d a.1) τ (cutRead d) a.2 := by
  obtain ⟨hP,h,ha,hb⟩ := reachedSignedClause_cell_valid d s q hLive
  let a := edgeLastVariable d q
  let b := edgeLastClause d q
  let M := actualFixedEdgeJoint d a b
  let V := M.map Prod.snd
  let ξ := clauseFixedCavity d b
  let X := interiorized clauseFieldVal
  let N := ProbabilityTheory.cond clausePortMarkIntensity (knownClauseEntrySign s)
  let Q := completedTransition ξ X τ (cutRead d) a.2
  let _ : IsFiniteMeasure M := by unfold M actualFixedEdgeJoint; infer_instance
  let _ : IsFiniteMeasure V := Measure.isFiniteMeasure_map _ _
  let _ : IsProbabilityMeasure ξ := cond_isProbabilityMeasure hb
  let _ : IsFiniteMeasure clausePortMarkIntensity := by
    unfold clausePortMarkIntensity clauseSignLaw
    infer_instance
  let _ : IsProbabilityMeasure N := cond_isProbabilityMeasure (clause_word_positive_mark_support s)
  have hy : Measurable (cutRead d) := measurable_subtypeVal.comp (windowField_meas d)
  have hY := fun u=>(windowField d u).property
  have hI : Integrable (fieldInverse ∘ X) ξ := by
    simpa only [pow_one,Function.comp_def,X,ξ,clauseFixedCavity] using
      (reportCavity_integrable (r:=literalClauseLabel d) clauseCavityRecordLaw (clauseInterior_moment 1) b)
  let _ : IsProbabilityMeasure Q := completedTransition_probability ξ
    (interiorized_measurable clauseFieldVal_measurable) hI τ hy hY a.2
  have hYp : 0<reverseBitMean (finiteBareCell d a.1) (cutRead d) a.2 := by
    by_contra! hz
    apply ha
    change variableCavityRecordLaw (variableLabelCell d a)=0
    rw [(literal_variable_likelihood d a ha).1,ENNReal.ofReal_of_nonpos hz,mul_zero]
  have hQ : Q=visibleTransition ξ X τ (cutRead d) a.2 := completedTransition_eq_live ξ X hAC hy hY hYp
  have hψ := clauseContinuationRead_measurable d (knownClauseParent d q)
  constructor
  · exact (Measure.isProbabilityMeasure_map_iff (μ:=Q.prod N) hψ.aemeasurable).2 inferInstance
  · rw [clause_markContinuation_literal_actual d s q hP hLive]
    refine (mul_le_mul_right (klDiv_map_le (V.prod N) (Q.prod N) hψ) _).trans_eq ?_
    rw [klDiv_prod_same_probability V Q N,hQ]
    exact physical_clause_record_bill d a b h ha hb τ

#print axioms actual_clause_masked_charge
end Response.SATModel.ReverseReport
