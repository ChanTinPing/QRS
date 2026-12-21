module

public import SATEnergyExactClauseFactory
public import SATEnergyOrdinaryCutoffBill
public import SATEnergyOrdinaryBoundedWordMass
public import SATEnergyActualFiniteCutWords
@[expose] public section

/-! Instantiate the deterministic finite factory with the genuine rooted
BP word laws, preserving signs and using the exact three-literal clause
rates. Only the integer scale, eventual isolate fit, and subsequent
window/repair estimates remain as real inputs. -/

noncomputable section
open scoped Classical ENNReal BigOperators Topology
open Finset Set MeasureTheory Filter Response.SATGraph
namespace Response.SATModel.CensusReturn

open EnergyBridge

variable {Y : Type} [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- The actual bare root stores (positive, negative); the generic
census join takes (negative, positive). The swap changes no literal sign. -/
private theorem negativeFirstBareLaw :
    Measure.map (fun w : RootVariableWorld => Prod.swap w.1) rootedVariableMarkedLaw = wholeStarLaw := by
  change Measure.map (Prod.swap ∘ Prod.fst) rootedVariableMarkedLaw = _
  rw [← Measure.map_map measurable_swap measurable_fst, rootedVariableMarkedLaw_bare]
  exact Measure.prod_swap

private def actualProjectedArms (d : ℕ) (φ : LiteralEdgeReport d → Y) (w : RootVariableWorld) :=
  (rawRead φ (actualVariableArmWord d false w),rawRead φ (actualVariableArmWord d true w))

omit [Fintype Y] [Nonempty Y] [MeasurableSingletonClass Y] in
private theorem actualProjectedArms_measurable (d : ℕ) {φ : LiteralEdgeReport d → Y}
    (hφ : Measurable φ) : Measurable (actualProjectedArms d φ) :=
  ((rawRead_meas hφ).comp (actualVariableArmWord_measurable d false)).prodMk
    ((rawRead_meas hφ).comp (actualVariableArmWord_measurable d true))

omit [Fintype Y] [Nonempty Y] [MeasurableSingletonClass Y] in
theorem actualProjectedVariableRooted_eq (d : ℕ) {φ : LiteralEdgeReport d → Y} (hφ : Measurable φ) :
    Measure.map (rawRead (projectActualSymbol d φ)) (actualVariableSignedWordLaw d) =
      rootedSignedWordLaw rootedVariableMarkedLaw (actualProjectedArms d φ) := by
  unfold actualVariableSignedWordLaw rootedSignedWordLaw
  rw [Measure.map_map (rawRead_meas (projectActualSymbol_measurable d hφ))
    (actualVariableSignedWord_measurable d)]
  congr 1
  funext w
  exact rawRead_joinSignedWords φ (actualVariableArmWord d false w) (actualVariableArmWord d true w)

theorem cutActualVariableLaw_finite (d D : ℕ) {φ : LiteralEdgeReport d → Y} (hφ : Measurable φ) :
    IsFiniteMeasure (cutActualVariableLaw d D φ) := by
  let : IsProbabilityMeasure rootedVariableMarkedLaw := by
    unfold rootedVariableMarkedLaw
    infer_instance
  let : IsProbabilityMeasure (actualVariableSignedWordLaw d) :=
    (Measure.isProbabilityMeasure_map_iff (actualVariableSignedWord_measurable d).aemeasurable).2
      inferInstance
  let : IsProbabilityMeasure (Measure.map (rawRead (projectActualSymbol d φ))
      (actualVariableSignedWordLaw d)) :=
    (Measure.isProbabilityMeasure_map_iff
      (rawRead_meas (projectActualSymbol_measurable d hφ)).aemeasurable).2 inferInstance
  apply splitLargeWordLaw_finite_of_tail
  rw [actualProjectedVariableRooted_eq d hφ]
  exact rooted_signed_cutoff_tail_finite (measurable_swap.comp measurable_fst) negativeFirstBareLaw
    (actualProjectedArms_measurable d hφ) (fun _ => rfl) (fun _ => rfl) D

omit [Fintype Y] [Nonempty Y] [MeasurableSingletonClass Y] in
theorem cutActualClauseLaw_finite (d : ℕ) (φ : LiteralEdgeReport d → Y) :
    IsFiniteMeasure (cutActualClauseLaw d φ) := by
  let : IsProbabilityMeasure rootedClauseWarningLaw := ⟨by
    have h := congrArg (fun μ : Measure BareTriple => μ Set.univ) rootedClauseBare_preserved
    rw [Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ] at h
    exact h.trans (show clauseBareLaw Set.univ = 1 from measure_univ)⟩
  let : IsProbabilityMeasure actualClauseSignedWordBase := by
    unfold actualClauseSignedWordBase
    infer_instance
  unfold cutActualClauseLaw actualClauseSignedWordLaw
  let : IsFiniteMeasure (ENNReal.ofReal Boundary.density •
      Measure.map (actualClauseSignedWord d) actualClauseSignedWordBase) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  infer_instance

abbrev actualVarWordType (Y : Type) (D : ℕ) := BoundedWord (Bool × Y) (max D 1)
def actualVarWordRates (d D : ℕ) (φ : LiteralEdgeReport d → Y) :
    actualVarWordType Y D → ℝ := boundedWordFrequency (cutActualVariableLaw d D φ) (max D 1)
def actualClWordRates (d : ℕ) (φ : LiteralEdgeReport d → Y) :
    ExactClauseWord (Bool × Y) → ℝ := exactClauseRates (cutActualClauseLaw d φ)

theorem actualFiniteProjectedRates_balance (d D : ℕ) {φ : LiteralEdgeReport d → Y}
    (hφ : Measurable φ) (a : Bool × Y) :
    realLeftSlots (actualVarWordRates d D φ) (fun t a => finitePortCount t.val a) a =
      realRightSlots (actualClWordRates d φ)
        (fun t a => finitePortCount (exactClauseWord t) a) a := by
  let : IsFiniteMeasure (cutActualVariableLaw d D φ) := cutActualVariableLaw_finite d D hφ
  let : IsFiniteMeasure (cutActualClauseLaw d φ) := cutActualClauseLaw_finite d φ
  exact actualProjectedWordRates_balance _ _ (cutActualVariable_degree d D φ)
    (cutActualClause_exact_degree d hφ) (actualCut_socket_exact d D hφ) a

/-- The defect-free deterministic part of the actual finite projected
factory, with the genuine word laws and additive filled-in rows.
This function does not claim that any fixed window has small entropy. -/
def fittedPaperFactoryOfActualProjection (d D N : ℕ) {φ : LiteralEdgeReport d → Y}
    (hφ : Measurable φ) [NeZero (integerMacroCount (typedCeil N (actualClWordRates d φ)))]
    (hSlack :
      let p := Fintype.card (VariableRows (positiveRoundedVariableCount N
        (fun v : actualVarWordType Y D => v.val) exactClauseWord
        (actualVarWordRates d D φ) (actualClWordRates d φ)))
      p - fittingPopulation Boundary.density p (integerMacroCount (typedCeil N (actualClWordRates d φ))) ≤
        (Finset.univ.filter (fun x => varRowDegree
          (positiveRoundedVariableCount N (fun v : actualVarWordType Y D => v.val) exactClauseWord
            (actualVarWordRates d D φ) (actualClWordRates d φ))
          (appendedSingletonRows (fun v : actualVarWordType Y D => v.val)) x = 0)).card) :
    PaperFactory Boundary.density :=
  fittedPaperFactoryOfRoundedWords N (fun v : actualVarWordType Y D => v.val) exactClauseWord
    (actualVarWordRates d D φ) (actualClWordRates d φ)
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg) (fun t => t.property)
    (actualFiniteProjectedRates_balance d D hφ) Boundary.density_pos hSlack Prod.fst


/-- The sign-preserving projected variable word before high-degree splitting. -/
def actualProjectedVariableLaw (d : ℕ) (φ : LiteralEdgeReport d → Y) :
    Measure (CountedReport (Bool × Y)) :=
  Measure.map (rawRead (projectActualSymbol d φ)) (actualVariableSignedWordLaw d)

omit [Fintype Y] [Nonempty Y] [MeasurableSingletonClass Y] in
theorem actualProjectedVariableLaw_probability (d : ℕ) {φ : LiteralEdgeReport d → Y} (hφ : Measurable φ) :
    IsProbabilityMeasure (actualProjectedVariableLaw d φ) := by
  let : IsProbabilityMeasure rootedVariableMarkedLaw := by unfold rootedVariableMarkedLaw; infer_instance
  let : IsProbabilityMeasure (actualVariableSignedWordLaw d) :=
    (Measure.isProbabilityMeasure_map_iff (actualVariableSignedWord_measurable d).aemeasurable).2
      inferInstance
  exact (Measure.isProbabilityMeasure_map_iff
    (rawRead_meas (projectActualSymbol_measurable d hφ)).aemeasurable).2 inferInstance

theorem actualProjectedVariableLaw_profile (d : ℕ) {φ : LiteralEdgeReport d → Y} (hφ : Measurable φ)
    (k : Bool → ℕ) :
    ((actualProjectedVariableLaw d φ) {w | signedProfile Prod.fst w = k}).toReal =
      signedPoissonReference k := by
  unfold actualProjectedVariableLaw
  rw [actualProjectedVariableRooted_eq d hφ]
  exact rooted_marked_wholeStar_signed_reference rootedVariableMarkedLaw
    (measurable_swap.comp measurable_fst) negativeFirstBareLaw (actualProjectedArms_measurable d hφ)
    (fun _ => rfl) (fun _ => rfl) k

theorem actualProjectedVariableLaw_tail_finite (d D : ℕ)
    {φ : LiteralEdgeReport d → Y} (hφ : Measurable φ) :
    largeWordSocketBudget (actualProjectedVariableLaw d φ) D ≠ ∞ := by
  unfold actualProjectedVariableLaw
  rw [actualProjectedVariableRooted_eq d hφ]
  exact rooted_signed_cutoff_tail_finite (measurable_swap.comp measurable_fst) negativeFirstBareLaw
    (actualProjectedArms_measurable d hφ) (fun _ => rfl) (fun _ => rfl) D

theorem actualProjectedVariableLaw_tail_toZero (d : ℕ)
    {φ : LiteralEdgeReport d → Y} (hφ : Measurable φ) :
    Tendsto (fun D => (largeWordSocketBudget (actualProjectedVariableLaw d φ) D).toReal) atTop (𝓝 0) := by
  unfold actualProjectedVariableLaw
  rw [actualProjectedVariableRooted_eq d hφ]
  exact rooted_signed_cutoff_tail_toZero (measurable_swap.comp measurable_fst) negativeFirstBareLaw
    (actualProjectedArms_measurable d hφ) (fun _ => rfl) (fun _ => rfl)

omit [Fintype Y] [Nonempty Y] [MeasurableSingletonClass Y] in
theorem cutActualClauseLaw_mass (d : ℕ) {φ : LiteralEdgeReport d → Y} (hφ : Measurable φ) :
    ((cutActualClauseLaw d φ) Set.univ).toReal = Boundary.density := by
  let : IsProbabilityMeasure rootedClauseWarningLaw := ⟨by
    have h := congrArg (fun μ : Measure BareTriple => μ Set.univ) rootedClauseBare_preserved
    rw [Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ] at h
    exact h.trans (show clauseBareLaw Set.univ = 1 from measure_univ)⟩
  let : IsProbabilityMeasure actualClauseSignedWordBase := by
    unfold actualClauseSignedWordBase
    infer_instance
  unfold cutActualClauseLaw actualClauseSignedWordLaw
  rw [Measure.map_apply (rawRead_meas (projectActualSymbol_measurable d hφ))
      MeasurableSet.univ, Set.preimage_univ, _root_.smul_apply, smul_eq_mul,
    Measure.map_apply (actualClauseSignedWord_measurable d) MeasurableSet.univ,
    Set.preimage_univ, measure_univ, mul_one, ENNReal.toReal_ofReal Boundary.density_pos.le]

end Response.SATModel.CensusReturn

#print axioms Response.SATModel.CensusReturn.actualFiniteProjectedRates_balance
#print axioms Response.SATModel.CensusReturn.fittedPaperFactoryOfActualProjection
