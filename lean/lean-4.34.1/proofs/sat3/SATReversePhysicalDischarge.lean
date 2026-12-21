module

public import SATReverseActualComparisonKernel
@[expose] public section

/-! The two orientations at a live original socket. Only the
visible reverse bare shape enters the renewed law. The true price is
weighted by the physical mass, before dividing by the old cell. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def cutBill (d : ℕ) (q : LiteralEdgeReport d) (c : PhysicalCut d q) (t : Bool) :=
  let a := edgeLastVariable d q
  let b := edgeLastClause d q
  if t then
    clauseCavityRecordLaw (clauseLabelCell d b) * actualShapeMass d a.1 *
      reverseRefreshBill (clauseFixedCavity d b) (interiorized clauseFieldVal)
        (finiteBareCell d a.1) c.v.law (cutRead d) a.2
  else
    variableCavityRecordLaw (variableLabelCell d a) * (actualShapeMass d b.1.1 * actualShapeMass d b.1.2) *
      reverseRefreshBill (variableFixedCavity d a) (interiorized variableFieldVal)
        ((finiteBareCell d b.1.1).prod (finiteBareCell d b.1.2)) (c.l.law.prod c.r.law)
        (pairCutRead d) b.2

theorem physicalPathCharge_discharged (d : ℕ) (s : Bool) (F : PhysicalCuts d)
    (a b : SignedLiteralEdgeReport d) (p : LiteralPath d a b)
    (h : (nativeLiteralWordSides d).portMass b ≠ 0) :
    physicalEdgeJoint (variableLabelCell d (edgeLastVariable d b.2) ×ˢ
      clauseLabelCell d (edgeLastClause d b.2)) * physicalPathCharge d s F a b p ≤
      cutBill d b.2 (F a b p) (afterRoute s p) := by
  have hc : wordSocketLaw (actualClauseSignedWordLaw d) {b} ≠ 0 := by
    rw [actualClauseSigned_socket]
    exact h
  have hv : wordSocketLaw (actualVariableSignedWordLaw d) {b} ≠ 0 := by
    rw [actualVariableSigned_socket]
    exact h
  obtain ⟨_,_,ha,hb⟩ := reachedSignedClause_cell_valid d b.1 b.2 hc
  let u := F a b p
  unfold physicalPathCharge
  dsimp only [physicalWordComparison,ite_true]
  cases hj : afterRoute s p with
  | true =>
    change _ * klDiv (markContinuation (actualClauseSignedWordLaw d) (b.1,b.2))
      (clauseForwardContinuation d b.1 b.2 u.v.law) ≤ _
    rw [clauseForwardContinuation,ite_eq_right hb]
    exact (actual_clause_masked_charge d b.1 b.2 hc _ u.v.law_absoluteContinuous).2
  | false =>
    change _ * klDiv (markContinuation (actualVariableSignedWordLaw d) (b.1,b.2))
      (variableForwardContinuation d b.1 b.2 (u.l.law.prod u.r.law)) ≤ _
    rw [variableForwardContinuation,ite_eq_right ha]
    let _ : IsFiniteMeasure (finiteBareCell d (edgeLastClause d b.2).1.2) := by
      unfold finiteBareCell reportCavity
      infer_instance
    exact (actual_variable_masked_charge d b.1 b.2 hv _
      (u.l.law_absoluteContinuous.prod u.r.law_absoluteContinuous)).2

#print axioms physicalPathCharge_discharged
end Response.SATModel.ReverseReport
