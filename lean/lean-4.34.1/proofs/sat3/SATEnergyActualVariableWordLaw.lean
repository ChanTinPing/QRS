module

public import SATEnergyActualVariableWords
public import SATEnergyOrdinaryJoinSignedWords
@[expose] public section

/-! Actual countable variable words without an introduced public
ordering of bare ports other than their two original ordered signed
arms. A socket's mark is evaluated at its literal address. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory Finset Response.SATModel.CensusReturn
namespace Response.SATModel.EnergyBridge

def actualVariableSignedWord (d : ℕ) (w : RootVariableWorld) :
    CountedReport (SignedLiteralEdgeReport d) :=
  joinSignedWords (actualVariableArmWord d false w) (actualVariableArmWord d true w)

theorem actualVariableSignedWord_measurable (d : ℕ) : Measurable (actualVariableSignedWord d) := by
  let _ : Nonempty (LiteralEdgeReport d) := ⟨(variablePortSymbol d false 0 (Classical.choice (inferInstance : Nonempty RootVariableWorld))).2⟩
  exact joinSignedWords_measurable.comp ((actualVariableArmWord_measurable d false).prodMk
    (actualVariableArmWord_measurable d true))

def actualVariableSignedWordLaw (d : ℕ) : Measure (CountedReport (SignedLiteralEdgeReport d)) :=
  Measure.map (actualVariableSignedWord d) rootedVariableMarkedLaw

theorem actualVariableMarkSum (d : ℕ) (f : SignedLiteralEdgeReport d→ℝ≥0∞) (w : RootVariableWorld) :
    wordErrors f (actualVariableSignedWord d w) =
        (∑ j : Fin (originalSignArm w.1 false).1,f (variablePortSymbol d false j.val w))+
        (∑ j : Fin (originalSignArm w.1 true).1,f (variablePortSymbol d true j.val w)) := by
  unfold actualVariableSignedWord wordErrors joinSignedWords
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left,Fin.addCases_right]
  rfl

theorem actualVariableSigned_socket_read (d : ℕ) {f : SignedLiteralEdgeReport d→ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z,f z ∂wordSocketLaw (actualVariableSignedWordLaw d)) =
      ∫⁻ w,(∑ j : Fin (originalSignArm w.1 false).1,f (variablePortSymbol d false j.val w))+
        (∑ j : Fin (originalSignArm w.1 true).1,f (variablePortSymbol d true j.val w)) ∂rootedVariableMarkedLaw := by
  change (∫⁻ z,f z ∂fullWordSocketLaw (actualVariableSignedWordLaw d))=_
  rw [fullWordSocketLaw_read _ hf,actualVariableSignedWordLaw,
    lintegral_map (wordErrors_measurable hf) (actualVariableSignedWord_measurable d)]
  simp_rw [actualVariableMarkSum]

#print axioms actualVariableSignedWord_measurable
#print axioms actualVariableSigned_socket_read
end Response.SATModel.EnergyBridge
