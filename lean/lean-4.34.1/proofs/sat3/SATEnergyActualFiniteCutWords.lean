module

public import SATEnergyActualSharedWordPalm
public import SATEnergyBoundedWordInventory
public import SATEnergyFiniteClauseInventory
@[expose] public section

/-! Instantiate the fixed finite alphabet and word-size factory comparison
from actual two-sided rooted laws. Any measurable symbol collapse is
permitted provided it keeps the physical sign. Long variable words are
split, never discarded from the socket inventory. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory
namespace Response.SATModel.EnergyBridge

variable {Y : Type} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

def projectActualSymbol (d : ℕ) (φ : LiteralEdgeReport d→Y) : SignedLiteralEdgeReport d→Bool×Y :=
  Prod.map id φ

omit [Fintype Y] [MeasurableSingletonClass Y] in
theorem projectActualSymbol_measurable (d : ℕ) {φ : LiteralEdgeReport d→Y} (hφ : Measurable φ) :
    Measurable (projectActualSymbol d φ) := measurable_id.prodMap hφ

def cutActualVariableLaw (d D : ℕ) (φ : LiteralEdgeReport d→Y) : Measure (CountedReport (Bool×Y)) :=
  splitLargeWordLaw (Measure.map (rawRead (projectActualSymbol d φ)) (actualVariableSignedWordLaw d)) D

def cutActualClauseLaw (d : ℕ) (φ : LiteralEdgeReport d→Y) : Measure (CountedReport (Bool×Y)) :=
  Measure.map (rawRead (projectActualSymbol d φ)) (actualClauseSignedWordLaw d)

theorem actualCut_socket_exact (d D : ℕ) {φ : LiteralEdgeReport d→Y} (hφ : Measurable φ) :
    wordSocketLaw (cutActualVariableLaw d D φ)=wordSocketLaw (cutActualClauseLaw d φ) :=
  split_projected_common_socket_marginals (projectActualSymbol_measurable d hφ)
    _ _ (actualSignedWords_shared_socket d) D

theorem cutActualVariable_degree (d D : ℕ) (φ : LiteralEdgeReport d→Y) :
    ∀ᵐ w ∂cutActualVariableLaw d D φ,w.1≤max D 1 :=
  splitLargeWordLaw_ae_degree _ D

omit [Fintype Y] [MeasurableSingletonClass Y] in
theorem cutActualClause_exact_degree (d : ℕ) {φ : LiteralEdgeReport d→Y} (hφ : Measurable φ) :
    ∀ᵐ w ∂cutActualClauseLaw d φ,w.1=3 := by
  have hA : MeasurableSet {w : CountedReport (Bool×Y) | w.1=3} :=
    countedDegreeNat_measurable (measurableSet_singleton 3)
  unfold cutActualClauseLaw actualClauseSignedWordLaw
  rw [ae_map_iff (rawRead_meas (projectActualSymbol_measurable d hφ)).aemeasurable hA]
  rw [ae_iff,_root_.smul_apply,smul_eq_mul]
  let T : Set (CountedReport (SignedLiteralEdgeReport d)) :=
    {a | ¬(rawRead (projectActualSymbol d φ) a).1=3}
  have hT : MeasurableSet T := (rawRead_meas (projectActualSymbol_measurable d hφ)) hA.compl
  change ENNReal.ofReal Boundary.density * Measure.map (actualClauseSignedWord d) actualClauseSignedWordBase T=0
  rw [Measure.map_apply (actualClauseSignedWord_measurable d) hT]
  have he : actualClauseSignedWord d ⁻¹' T=∅ := by
    ext w
    change ¬(3:ℕ)=3 ↔ w∈(∅ : Set (LiteralEdgeWorld×(Fin 3→Bool)))
    simp
  rw [he,measure_empty,mul_zero]

theorem actualCut_variable_inventory (d D : ℕ) (φ : LiteralEdgeReport d→Y) (a : Bool×Y) :
    wordSocketLaw (cutActualVariableLaw d D φ) {a} =
      ∑ w : BoundedWord (Bool×Y) (max D 1),
        boundedWordLaw (cutActualVariableLaw d D φ) (max D 1) {w}*
              (finitePortCount w.val a : ℝ≥0∞) :=
  finiteWord_socket_equation _ _ (cutActualVariable_degree d D φ) a

#print axioms actualCut_socket_exact
#print axioms cutActualClause_exact_degree
#print axioms actualCut_variable_inventory
end Response.SATModel.EnergyBridge
