module

public import SATReverseNativeSignedPalm
public import SATEnergyActualSharedWordPalm
@[expose] public section

/-! Countable two-marked reversal instantiated with both actual native
3-SAT word laws. The common socket intensity is a theorem on both sides. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory
open Response.SATModel Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def nativeLiteralWordSides (d : ℕ) : ActualWordSides (SignedLiteralEdgeReport d) :=
  literalWordSides d (actualVariableSignedWordLaw d) (actualVariableSigned_socket d)

theorem nativeLiteralWordSides_apply_clause (d : ℕ) :
    (nativeLiteralWordSides d).law true=actualClauseSignedWordLaw d :=
  rfl

theorem nativeLiteralWordSides_apply_variable (d : ℕ) :
    (nativeLiteralWordSides d).law false=actualVariableSignedWordLaw d :=
  rfl

theorem nativeLiteralPath_reversal (d : ℕ) {a b : SignedLiteralEdgeReport d}
    (cost : WordPath (SignedLiteralEdgeReport d) a b→ℝ≥0∞) :
    let W := nativeLiteralWordSides d
    (∑' p : WordPath (SignedLiteralEdgeReport d) a b, realSignedSocketIntensity d {a}*p.mass W*cost p) =
      ∑' q : WordPath (SignedLiteralEdgeReport d) b a, realSignedSocketIntensity d {b}*q.mass W*cost q.reverse :=
  literalSignedPath_reversal d (actualVariableSignedWordLaw d) (actualVariableSigned_socket d) cost

#print axioms nativeLiteralWordSides_apply_clause
#print axioms nativeLiteralWordSides_apply_variable
#print axioms nativeLiteralPath_reversal
end Response.SATModel.ReverseReport

