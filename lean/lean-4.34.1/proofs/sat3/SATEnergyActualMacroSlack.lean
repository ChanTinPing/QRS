module

public import SATEnergyActualProjectedFactory
public import SATEnergyBoundedRateEvents
public import SATEnergyRoundedPopulation
@[expose] public section

/-! The two purely deterministic existence requirements of the actual
projected factory are eventually met. First choose the degree cutoff
so its true excess socket mass is below the true isolated-variable
mass. Then take the integer scale large with the finite alphabet fixed.
No fixed-window repair or information estimate is inferred here. -/

noncomputable section
open scoped Classical ENNReal BigOperators Topology
open MeasureTheory Set Finset Filter Response.SATGraph
namespace Response.SATModel.CensusReturn

open EnergyBridge

variable {Y : Type} [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

def actualIsolateProbability : ℝ := signedPoissonReference (fun _ => 0)

theorem actualIsolateProbability_pos : 0 < actualIsolateProbability :=
  signedPoissonReference_pos _

omit [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] in
private theorem zeroSignedProfile_iff (w : CountedReport (Bool × Y)) :
    signedProfile Prod.fst w = (fun _ => 0) ↔ w.1 = 0 := by
  have ht := signedProfile_total Prod.fst w
  constructor
  · intro h
    rw [h] at ht
    exact ht.symm
  · intro h
    rw [h] at ht
    obtain ⟨h₀,h₁⟩ := Nat.add_eq_zero_iff.mp ht
    funext b
    cases b
    · exact h₀
    · exact h₁

theorem trueCutVariable_zero_mass (d D : ℕ) {φ : LiteralEdgeReport d → Y} (hφ : Measurable φ) :
    ((cutActualVariableLaw d D φ) {w | w.1 = 0}).toReal = actualIsolateProbability := by
  let μ := actualProjectedVariableLaw d φ
  let S := {w : CountedReport (Bool × Y) | w.1 = 0}
  have hS : MeasurableSet S := degree_atom_measurable 0
  have hNo : ∀ x : Bool × Y, singletonPortWord x ∉ S := by
    intro x h
    exact (by decide : (1 : ℕ) ≠ 0) h
  have hs : S ∩ {w : CountedReport (Bool × Y) | w.1 ≤ D} = S := by
    refine Set.inter_eq_left.mpr ?_
    intro w hw
    have h0 : w.1 = 0 := hw
    change w.1 ≤ D
    rw [h0]
    exact Nat.zero_le D
  change ((splitLargeWordLaw μ D) S).toReal = _
  rw [split_word_measure_no_singletons μ D hS hNo,hs]
  have hz : S = {w | signedProfile Prod.fst w = (fun _ => 0)} := by
    ext w
    exact (zeroSignedProfile_iff w).symm
  rw [hz]
  exact actualProjectedVariableLaw_profile d hφ _

theorem trueCutVariable_total_bounds (d D : ℕ) {φ : LiteralEdgeReport d → Y} (hφ : Measurable φ) :
    let P := ((cutActualVariableLaw d D φ) Set.univ).toReal
    1 ≤ P ∧ P ≤ 1 + (largeWordSocketBudget (actualProjectedVariableLaw d φ) D).toReal := by
  let μ := actualProjectedVariableLaw d φ
  let : IsProbabilityMeasure μ := actualProjectedVariableLaw_probability d hφ
  let : IsFiniteMeasure (splitLargeWordLaw μ D) := cutActualVariableLaw_finite d D hφ
  have htail : largeWordSocketBudget μ D ≠ ∞ := actualProjectedVariableLaw_tail_finite d D hφ
  change 1 ≤ ((splitLargeWordLaw μ D) Set.univ).toReal ∧
    ((splitLargeWordLaw μ D) Set.univ).toReal ≤ 1 + (largeWordSocketBudget μ D).toReal
  have hu : μ Set.univ = 1 := measure_univ
  constructor
  · have h := split_word_measure_total_ge μ D
    rw [hu] at h
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (measure_ne_top (splitLargeWordLaw μ D) _) h
  · have h := splitLargeWordLaw_count_le μ D
    rw [hu] at h
    have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,htail⟩) h
    simpa only [ENNReal.toReal_add ENNReal.one_ne_top htail,ENNReal.toReal_one] using hle

def trueProjectedMacroP (d D N : ℕ) (φ : LiteralEdgeReport d → Y) : ℕ :=
  Fintype.card (VariableRows (positiveRoundedVariableCount N
    (fun v : actualVarWordType Y D => v.val) exactClauseWord
    (actualVarWordRates d D φ) (actualClWordRates d φ)))

def trueProjectedMacroM (d N : ℕ) (φ : LiteralEdgeReport d → Y) : ℕ :=
  integerMacroCount (typedCeil N (actualClWordRates d φ))

def trueProjectedMacroI (d D N : ℕ) (φ : LiteralEdgeReport d → Y) : ℕ :=
  roundedIsolateRows N (fun v : actualVarWordType Y D => v.val) (actualVarWordRates d D φ)

theorem actualProjected_population_limits (d D : ℕ)
    {φ : LiteralEdgeReport d → Y} (hφ : Measurable φ) :
    Tendsto (fun N : ℕ => (trueProjectedMacroP d D N φ : ℝ) / N) atTop
      (𝓝 ((cutActualVariableLaw d D φ) Set.univ).toReal) ∧
    Tendsto (fun N : ℕ => (trueProjectedMacroM d N φ : ℝ) / N) atTop (𝓝 Boundary.density) ∧
    Tendsto (fun N : ℕ => (trueProjectedMacroI d D N φ : ℝ) / N) atTop (𝓝 actualIsolateProbability) := by
  let : IsFiniteMeasure (cutActualVariableLaw d D φ) := cutActualVariableLaw_finite d D hφ
  let : IsFiniteMeasure (cutActualClauseLaw d φ) := cutActualClauseLaw_finite d φ
  have hC := cutActualClause_exact_degree d hφ
  have hC' : ∀ᵐ w ∂cutActualClauseLaw d φ, w.1 ≤ 3 := hC.mono (fun _ h => h.le)
  have hV := cutActualVariable_degree d D φ
  have ha := typed_population_limits (fun v : actualVarWordType Y D => v.val) exactClauseWord
    (actualVarWordRates d D φ) (actualClWordRates d φ)
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
    (actualFiniteProjectedRates_balance d D hφ)
  have htotalC : (∑ t, actualClWordRates d φ t) = Boundary.density := by
    unfold actualClWordRates
    have h := exactClauseRates_sum (cutActualClauseLaw d φ) hC (fun _ => 1)
    simp only [mul_one] at h
    rw [h,boundedWordRates_total _ _ hC',cutActualClauseLaw_mass d hφ]
  have htotalV : (∑ t, actualVarWordRates d D φ t) = ((cutActualVariableLaw d D φ) Set.univ).toReal :=
    boundedWordRates_total _ _ hV
  have hI : (∑ t ∈ Finset.univ.filter (fun t : actualVarWordType Y D => t.val.1 = 0),
        actualVarWordRates d D φ t) = actualIsolateProbability := by
    unfold actualVarWordRates
    calc
      _ = ∑ w ∈ Finset.univ.filter (fun w : BoundedWord (Bool × Y) (max D 1) => w.val.1 = 0),
          boundedWordFrequency (cutActualVariableLaw d D φ) (max D 1) w := by
        apply Finset.sum_congr
        · ext t
          simp
        · intro _ _
          rfl
      _ = _ := (boundedWordRates_event _ _ hV (fun t => t.1 = 0)).trans
        (trueCutVariable_zero_mass d D hφ)
  exact ⟨by simpa only [trueProjectedMacroP,htotalV] using ha.1,
    by simpa only [trueProjectedMacroM,htotalC] using ha.2.1,
    by simpa only [trueProjectedMacroI,hI] using ha.2.2⟩

theorem actualProjectedFactory_scales (d : ℕ) {φ : LiteralEdgeReport d → Y} (hφ : Measurable φ) :
    ∀ᶠ D : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      0 < trueProjectedMacroM d N φ ∧
      trueProjectedMacroP d D N φ -
        fittingPopulation Boundary.density (trueProjectedMacroP d D N φ) (trueProjectedMacroM d N φ) ≤
          trueProjectedMacroI d D N φ := by
  have ht := actualProjectedVariableLaw_tail_toZero d hφ
  filter_upwards [ht.eventually (gt_mem_nhds actualIsolateProbability_pos)] with D hD
  obtain ⟨hP₀,hP₁⟩ := trueCutVariable_total_bounds d D hφ
  obtain ⟨hp,hm,hi⟩ := actualProjected_population_limits d D hφ
  have hslack : ((cutActualVariableLaw d D φ) Set.univ).toReal -
      min (((cutActualVariableLaw d D φ) Set.univ).toReal) (Boundary.density/Boundary.density) <
      actualIsolateProbability := by
    rw [div_self Boundary.density_pos.ne', min_eq_right hP₀]
    linarith
  have hf := fittingPopulation_paid_by_isolates Boundary.density_pos _ _ _ hp hm hi hslack
  filter_upwards [hf,hm.eventually (lt_mem_nhds Boundary.density_pos)] with N hN hmN
  refine ⟨Nat.pos_of_ne_zero (fun hz => ?_),hN⟩
  rw [hz,Nat.cast_zero,zero_div] at hmN
  exact (lt_irrefl _) hmN


/-- Genuine projected PaperFactory instances exist at all sufficiently
large inner integer scales after a sufficiently large outer cutoff.
The macro still requires a real probability and repair argument. -/
theorem actualProjectedFactory_cofinal (d : ℕ) {φ : LiteralEdgeReport d → Y} (hφ : Measurable φ) :
    ∀ᶠ D : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      trueProjectedMacroP d D N φ -
        fittingPopulation Boundary.density (trueProjectedMacroP d D N φ) (trueProjectedMacroM d N φ) ≤
          trueProjectedMacroI d D N φ ∧
      ∃ F : PaperFactory Boundary.density, F.u = trueProjectedMacroM d N φ := by
  filter_upwards [actualProjectedFactory_scales d hφ] with D hD
  filter_upwards [hD] with N hN
  let : NeZero (integerMacroCount (typedCeil N (actualClWordRates d φ))) :=
    ⟨hN.1.ne'⟩
  have hslack :
      let p := Fintype.card (VariableRows (positiveRoundedVariableCount N
        (fun v : actualVarWordType Y D => v.val) exactClauseWord
        (actualVarWordRates d D φ) (actualClWordRates d φ)))
      p - fittingPopulation Boundary.density p (integerMacroCount (typedCeil N (actualClWordRates d φ))) ≤
        (Finset.univ.filter (fun x => varRowDegree
          (positiveRoundedVariableCount N (fun v : actualVarWordType Y D => v.val) exactClauseWord
            (actualVarWordRates d D φ) (actualClWordRates d φ))
          (appendedSingletonRows (fun v : actualVarWordType Y D => v.val)) x = 0)).card := by
    dsimp only
    have hh := roundedIsolateRows_eq N (fun v : actualVarWordType Y D => v.val) exactClauseWord
      (actualVarWordRates d D φ) (actualClWordRates d φ)
    exact hN.2.trans_eq hh.symm
  exact ⟨hN.2, fittedPaperFactoryOfActualProjection d D N hφ hslack, rfl⟩

end Response.SATModel.CensusReturn

#print axioms Response.SATModel.CensusReturn.trueCutVariable_zero_mass
#print axioms Response.SATModel.CensusReturn.actualProjectedFactory_scales

#print axioms Response.SATModel.CensusReturn.actualProjectedFactory_cofinal
