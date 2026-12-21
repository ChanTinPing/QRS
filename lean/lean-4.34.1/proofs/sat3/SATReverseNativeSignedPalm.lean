module

public import SATReverseActualWordPaths
public import SATEnergyActualClauseWords
@[expose] public section

/-! The countable reversal interface at the physical signed
XXV alphabet. The clause socket law is not a supplied equality.
The variable native word socket equality is kept explicit until
the physical variable-mark Campbell result is plugged in. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory Set Response.ER
open Response.SATModel Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def realSignedSocketIntensity (d : ℕ) : Measure (SignedLiteralEdgeReport d) :=
  (3*ENNReal.ofReal Boundary.density) • signedActualEdgeLaw d

theorem realSignedSocketIntensity_finite (d : ℕ) :
    IsFiniteMeasure (realSignedSocketIntensity d) := by
  have hP : IsProbabilityMeasure (signedActualEdgeLaw d) :=
    (Measure.isProbabilityMeasure_map_iff (signedActualEdgeReport_measurable d).aemeasurable).2 inferInstance
  refine ⟨?_⟩
  rw [realSignedSocketIntensity,_root_.smul_apply,smul_eq_mul,measure_univ,mul_one]
  exact ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top

def literalWordSides (d : ℕ) (V : Measure (CountedReport (SignedLiteralEdgeReport d)))
    (hV : wordSocketLaw V=realSignedSocketIntensity d) :
    ActualWordSides (SignedLiteralEdgeReport d) where
  law b := if b then actualClauseSignedWordLaw d else V
  ports := realSignedSocketIntensity d
  same b := by cases b
               · exact hV
               · exact actualClauseSigned_socket d
  finitePorts := realSignedSocketIntensity_finite d

theorem literalSignedPath_reversal (d : ℕ)
    (V : Measure (CountedReport (SignedLiteralEdgeReport d)))
    (hV : wordSocketLaw V=realSignedSocketIntensity d) {a b : SignedLiteralEdgeReport d}
    (cost : WordPath (SignedLiteralEdgeReport d) a b→ℝ≥0∞) :
    let W := literalWordSides d V hV
    (∑' p : WordPath (SignedLiteralEdgeReport d) a b, realSignedSocketIntensity d {a}*p.mass W*cost p) =
      ∑' q : WordPath (SignedLiteralEdgeReport d) b a, realSignedSocketIntensity d {b}*q.mass W*cost q.reverse :=
  wordPath_reversal_sum (literalWordSides d V hV) cost

#print axioms realSignedSocketIntensity_finite
#print axioms literalSignedPath_reversal
end Response.SATModel.ReverseReport

