module

public import SATReverseVariableLabelCell
public import SATReverseActualMaskedClauseWord
public import SATReverseActualClauseTilt
@[expose] public section

/-! Actual variable continuation on every reachable literal cell. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter ProbabilityTheory Set InformationTheory
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

theorem normLaw_comp_markov {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (K : Kernel A B) [IsMarkovKernel K] (μ : Measure A) :
    normLaw (K ∘ₘ μ)=K ∘ₘ normLaw μ := by
  have he : (K ∘ₘ μ) univ=μ univ := by
    rw [Measure.bind_apply MeasurableSet.univ K.aemeasurable]
    simp
  rw [normLaw,he,normLaw,Measure.comp_smul]

theorem variable_markContinuation_actual (d : ℕ) (s : Bool) (q : LiteralEdgeReport d)
    (hLive : (wordSocketLaw (actualVariableSignedWordLaw d)) {(s,q)}≠0) :
    markContinuation (actualVariableSignedWordLaw d) (s,q)=
      variablePanelKernel d s (panelOfEdge d q) ∘ₘ
        (actualFixedEdgeJoint d (edgeLastVariable d q) (edgeLastClause d q)).map Prod.fst := by
  have hCl := hLive
  rw [actualSignedWords_shared_socket d] at hCl
  have hP := (reachedSignedClause_cell_valid d s q hCl).1
  have hNorm {A : Type} [MeasurableSpace A] (μ : Measure A) (T : Set A) :
      ProbabilityTheory.cond μ T=normLaw (μ.restrict T) := by
    rw [ProbabilityTheory.cond,normLaw,Measure.restrict_apply_univ]
  rw [markContinuation,ite_eq_right hLive,hNorm,variable_atPort_restrict,
    normLaw_smul _ (ENNReal.ofReal_pos.mpr Response.SATModel.Boundary.rate_pos).ne' ENNReal.ofReal_ne_top,
    normLaw_comp_markov,← nestedJoint_eq_fixed d q hP,Measure.map_map measurable_fst bipartiteSplit_measurable]
  congr 1
  change normLaw ((rootedClauseWarningLaw.restrict (rootPublicCell d q)).map edgeVariableRead)=
    (ProbabilityTheory.cond rootedClauseWarningLaw (rootPublicCell d q)).map edgeVariableRead
  rw [normLaw,Measure.map_apply edgeVariableRead_measurable MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply_univ,ProbabilityTheory.cond,Measure.map_smul _ edgeVariableRead_measurable.aemeasurable]

def maskedVariableContinuation (d : ℕ) (s : Bool) (q : LiteralEdgeReport d)
    (τ : Measure (FieldWindow d × FieldWindow d)) :=
  let ξ := variableFixedCavity d (edgeLastVariable d q)
  let Q := completedTransition ξ (interiorized variableFieldVal) τ (pairCutRead d) q.2.2
  variablePanelKernel d s (panelOfEdge d q) ∘ₘ Q

theorem actual_variable_masked_charge (d : ℕ) (s : Bool) (q : LiteralEdgeReport d)
    (hLive : (wordSocketLaw (actualVariableSignedWordLaw d)) {(s,q)}≠0)
    (τ : Measure (FieldWindow d × FieldWindow d)) [IsFiniteMeasure τ]
    (hAC : (finiteBareCell d (edgeLastClause d q).1.1).prod
      (finiteBareCell d (edgeLastClause d q).1.2) ≪ τ) :
    let a := edgeLastVariable d q
    let b := edgeLastClause d q
    let ξ := variableFixedCavity d a
    let X := interiorized variableFieldVal
    IsProbabilityMeasure (maskedVariableContinuation d s q τ) ∧
    physicalEdgeJoint (variableLabelCell d a ×ˢ clauseLabelCell d b) *
      klDiv (markContinuation (actualVariableSignedWordLaw d) (s,q)) (maskedVariableContinuation d s q τ) ≤
    variableCavityRecordLaw (variableLabelCell d a) * (actualShapeMass d b.1.1 * actualShapeMass d b.1.2) *
      reverseRefreshBill ξ X ((finiteBareCell d b.1.1).prod (finiteBareCell d b.1.2)) τ (pairCutRead d) b.2 := by
  have hCl := hLive
  rw [actualSignedWords_shared_socket d] at hCl
  obtain ⟨_,h,ha,hb⟩ := reachedSignedClause_cell_valid d s q hCl
  let a := edgeLastVariable d q
  let b := edgeLastClause d q
  let M := actualFixedEdgeJoint d a b
  let V := M.map Prod.fst
  let ξ := variableFixedCavity d a
  let X := interiorized variableFieldVal
  let Q := completedTransition ξ X τ (pairCutRead d) b.2
  let K := variablePanelKernel d s (panelOfEdge d q)
  let _ : IsFiniteMeasure M := by unfold M actualFixedEdgeJoint; infer_instance
  let _ : IsFiniteMeasure V := Measure.isFiniteMeasure_map _ _
  let _ : IsProbabilityMeasure ξ := cond_isProbabilityMeasure ha
  have hM : Measurable (cutRead d) := measurable_subtypeVal.comp (windowField_meas d)
  have hy : Measurable (pairCutRead d) := (hM.comp measurable_snd).mul (hM.comp measurable_fst)
  have hY := pairCutRead_mem d
  have hI : Integrable (fieldInverse ∘ X) ξ := by
    simpa only [pow_one,Function.comp_def,X,ξ,variableFixedCavity] using
      (reportCavity_integrable (r:=literalVariableLabel d) variableCavityRecordLaw (variableInterior_moment 1) a)
  let _ : IsProbabilityMeasure Q := completedTransition_probability ξ
    (interiorized_measurable variableFieldVal_measurable) hI τ hy hY b.2
  have hYp : 0<reverseBitMean ((finiteBareCell d b.1.1).prod (finiteBareCell d b.1.2)) (pairCutRead d) b.2 := by
    by_contra! hz
    apply hb
    change clauseCavityRecordLaw (clauseLabelCell d b)=0
    rw [(literal_clause_likelihood d b hb).1,ENNReal.ofReal_of_nonpos hz,mul_zero]
  have hQ : Q=visibleTransition ξ X τ (pairCutRead d) b.2 := completedTransition_eq_live ξ X hAC hy hY hYp
  constructor
  · change IsProbabilityMeasure (K ∘ₘ Q)
    infer_instance
  · rw [variable_markContinuation_actual d s q hLive]
    refine (mul_le_mul_right (klDiv_comp_right_le V Q K) _).trans_eq ?_
    rw [hQ]
    exact physical_variable_record_bill d a b h ha hb τ

#print axioms variable_markContinuation_actual
#print axioms actual_variable_masked_charge
end Response.SATModel.ReverseReport
