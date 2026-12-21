module

public import SATEnergyActualWordConditional
@[expose] public section

/-! SOURCE-ONLY pending actual named-world objects.
Finite WordCylinder recursion is exactly the genuine positive-cell
conditional expectation of its one matched-parent read and ordered
child contributions, in the same literal world at each depth. This is
only the finite-depth interface; the full limiting physical child
independence/pointwise identification must be supplied separately. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory Finset
namespace Response.SATModel.EnergyBridge

variable {X : Type} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]

def cylinderNodeRead (ν : Bool→Measure (CountedReport X)) (s : Bool) (k : ℕ)
    (P : AtWordPort X→Bool) (children : Fin k→WordCylinder X) (p : AtWordPort X) : ℝ≥0∞ :=
  if h : p.1.1=k then
    if P p then ∏ j ∈ univ.erase (Fin.cast h p.2),
      wordCylinderRead ν (children j) (!s) (p.1.2 (Fin.cast h.symm j))
    else 0
  else 0

theorem cylinderNodeRead_bound (ν : Bool→Measure (CountedReport X)) (s : Bool) (k : ℕ)
    (P : AtWordPort X→Bool) (children : Fin k→WordCylinder X)
    (hν : ∀ b,IsFiniteMeasure (wordSocketLaw (ν b))) (p : AtWordPort X) :
    cylinderNodeRead ν s k P children p ≤ 1 := by
  unfold cylinderNodeRead
  split
  · split
    · apply Finset.prod_le_one
      intro j _
      exact wordCylinderRead_le_one ν hν _ _ _
    · exact zero_le_one
  · exact zero_le_one

theorem cylinderNodeRead_real_bound (ν : Bool→Measure (CountedReport X)) (s : Bool) (k : ℕ)
    (P : AtWordPort X→Bool) (children : Fin k→WordCylinder X)
    (hν : ∀ b,IsFiniteMeasure (wordSocketLaw (ν b))) (p : AtWordPort X) :
    ‖(cylinderNodeRead ν s k P children p).toReal‖≤1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg,← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (cylinderNodeRead_bound ν s k P children hν p)

theorem wordCylinder_openWord_real (ν : Bool→Measure (CountedReport X)) (s : Bool) (a : X) (k : ℕ)
    (P : AtWordPort X→Bool) (children : Fin k→WordCylinder X)
    (hν : ∀ b,IsFiniteMeasure (wordSocketLaw (ν b))) :
    (wordCylinderRead ν (.openWord k P children) s a).toReal =
      ∫ p,(cylinderNodeRead ν s k P children p).toReal ∂markContinuation (ν s) a := by
  have hm : Measurable (cylinderNodeRead ν s k P children) := measurable_of_countable _
  have hFin : ∀ᵐ p ∂markContinuation (ν s) a,cylinderNodeRead ν s k P children p < ⊤ :=
    Filter.Eventually.of_forall (fun p => (cylinderNodeRead_bound ν s k P children hν p).trans_lt ENNReal.one_lt_top)
  unfold wordCylinderRead
  exact (integral_toReal hm.aemeasurable hFin).symm

def actualSignedWordSide (d : ℕ) (s : Bool) : Measure (CountedReport (SignedLiteralEdgeReport d)) :=
  if s then actualClauseSignedWordLaw d else actualVariableSignedWordLaw d

theorem actualSignedWordSide_socket_finite (d : ℕ) (s : Bool) :
    IsFiniteMeasure (wordSocketLaw (actualSignedWordSide d s)) := by
  cases s
  · change IsFiniteMeasure (wordSocketLaw (actualVariableSignedWordLaw d))
    rw [actualVariableSigned_socket]
    exact ⟨by rw [_root_.smul_apply,smul_eq_mul,measure_univ,mul_one]; exact
      ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top⟩
  · change IsFiniteMeasure (wordSocketLaw (actualClauseSignedWordLaw d))
    rw [← actualSignedWords_shared_socket,actualVariableSigned_socket]
    exact ⟨by rw [_root_.smul_apply,smul_eq_mul,measure_univ,mul_one]; exact
      ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top⟩

theorem actualVariableCylinder_read_condExp (d k : ℕ)
    (P : AtWordPort (SignedLiteralEdgeReport d)→Bool)
    (children : Fin k→WordCylinder (SignedLiteralEdgeReport d)) :
    (fun w => (wordCylinderRead (actualSignedWordSide d) (.openWord k P children) false
      (atPortLabel (actualVariableNamedRead d w))).toReal) =ᵐ[actualVariableNamedWorldLaw]
    actualVariableNamedWorldLaw[(fun p=>(cylinderNodeRead (actualSignedWordSide d) false k P children p).toReal)
      ∘ actualVariableNamedRead d |
      (inferInstance : MeasurableSpace (SignedLiteralEdgeReport d)).comap (atPortLabel ∘ actualVariableNamedRead d)] := by
  simp_rw [wordCylinder_openWord_real _ _ _ _ _ _ (actualSignedWordSide_socket_finite d)]
  exact variableWordRead_actual_condExp d _
    (cylinderNodeRead_real_bound _ _ _ _ _ (actualSignedWordSide_socket_finite d))

theorem actualClauseCylinder_read_condExp (d k : ℕ)
    (P : AtWordPort (SignedLiteralEdgeReport d)→Bool)
    (children : Fin k→WordCylinder (SignedLiteralEdgeReport d)) :
    (fun w => (wordCylinderRead (actualSignedWordSide d) (.openWord k P children) true
      (atPortLabel (actualClauseNamedRead d w))).toReal) =ᵐ[actualClauseNamedWorldLaw]
    actualClauseNamedWorldLaw[(fun p=>(cylinderNodeRead (actualSignedWordSide d) true k P children p).toReal)
      ∘ actualClauseNamedRead d |
      (inferInstance : MeasurableSpace (SignedLiteralEdgeReport d)).comap (atPortLabel ∘ actualClauseNamedRead d)] := by
  simp_rw [wordCylinder_openWord_real _ _ _ _ _ _ (actualSignedWordSide_socket_finite d)]
  exact clauseWordRead_actual_condExp d _
    (cylinderNodeRead_real_bound _ _ _ _ _ (actualSignedWordSide_socket_finite d))

#print axioms actualVariableCylinder_read_condExp
#print axioms actualClauseCylinder_read_condExp
end Response.SATModel.EnergyBridge
