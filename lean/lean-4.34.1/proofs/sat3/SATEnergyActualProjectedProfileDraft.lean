module

public import SATEnergyActualMacroSlack
public import SATEnergyRetainedFactoryProfilesDraft
@[expose] public section

/-! Fix the actual report depth, projection and cutoff
before the integer scale. This module does not assume repair or score. -/

noncomputable section
open scoped Classical BigOperators ENNReal Topology
open Finset Filter MeasureTheory Response.ER Response.SATGraph
namespace Response.SATModel.CensusReturn

open EnergyBridge

private theorem shape_signedWord_degree {A : Type} (s : A → Bool) (w : CountedReport A) :
    degree (signedProfile s w) = w.1 := by
  simpa only [degree, Fintype.sum_bool, add_comm] using signedProfile_total s w

section ActualProjection

variable {Y : Type} [Fintype Y] [Nonempty Y]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]

omit [Nonempty Y] in
private theorem split_profile_ge_when_short (ν : Measure (CountedReport (Bool × Y)))
    (D : ℕ) (a : Shape) (ha : degree a ≤ D) :
    ν {w | signedProfile Prod.fst w = a} ≤
      splitLargeWordLaw ν D {w | signedProfile Prod.fst w = a} := by
  let S : Set (CountedReport (Bool × Y)) := {w | signedProfile Prod.fst w = a}
  let _ : MeasurableSingletonClass (CountedReport (Bool × Y)) := countedReport_singleton
  have hS : MeasurableSet S := (Set.to_countable S).measurableSet
  change ν S ≤ splitLargeWordLaw ν D S
  rw [← lintegral_indicator_one (μ := ν) hS, splitLargeWordLaw,
    Measure.bind_apply hS (splitLargeWord_measurable D).aemeasurable]
  apply lintegral_mono
  intro w
  by_cases hw : w ∈ S
  · have he : signedProfile Prod.fst w = a := hw
    have hl : w.1 ≤ D := by
      rw [← shape_signedWord_degree Prod.fst w, he]
      exact ha
    simp [splitLargeWord, hl, Measure.dirac_apply' w hS, hw]
  · rw [Set.indicator_of_notMem hw]
    exact bot_le

private theorem actual_cut_profile_mass_ge (d D : ℕ) {φ : LiteralEdgeReport d → Y}
    (hφ : Measurable φ) (a : Shape) (ha : degree a ≤ D) :
    shapeLaw Boundary.density a ≤
      coarseRowMass (fun w : actualVarWordType Y D => signedProfile Prod.fst w.val)
        (actualVarWordRates d D φ) a := by
  let S : Set (CountedReport (Bool × Y)) := {w | signedProfile Prod.fst w = a}
  let μ := cutActualVariableLaw d D φ
  let ν := actualProjectedVariableLaw d φ
  let : IsFiniteMeasure μ := cutActualVariableLaw_finite d D hφ
  have hμ := coarse_boundedWord_signedProfile_mass μ (max D 1)
    (cutActualVariable_degree d D φ) Prod.fst a
  rw [show shapeLaw Boundary.density a = signedPoissonReference a from rfl,
    ← actualProjectedVariableLaw_profile d hφ a]
  change (ν S).toReal ≤ coarseRowMass
    (fun w : actualVarWordType Y D => signedProfile Prod.fst w.val)
    (boundedWordFrequency μ (max D 1)) a
  rw [hμ]
  apply ENNReal.toReal_mono (measure_ne_top μ S)
  exact split_profile_ge_when_short ν D a ha

omit [Nonempty Y] [MeasurableSingletonClass Y] in
private theorem actual_floor_profile_tendsto (d D : ℕ) (φ : LiteralEdgeReport d → Y)
    (a : Shape) :
    Tendsto (fun N : ℕ => (coarseRowCount
      (fun w : actualVarWordType Y D => signedProfile Prod.fst w.val)
      (typedFloor N (actualVarWordRates d D φ)) a : ℝ) / N)
      atTop (𝓝 (coarseRowMass
        (fun w : actualVarWordType Y D => signedProfile Prod.fst w.val)
        (actualVarWordRates d D φ) a)) := by
  unfold coarseRowCount coarseRowMass
  simp only [Nat.cast_sum, Finset.sum_div]
  exact tendsto_finsetSum _ (fun w _ =>
    typed_floor_density (actualVarWordRates d D φ) w ENNReal.toReal_nonneg)

private theorem actual_floor_profile_margin (d D : ℕ) {φ : LiteralEdgeReport d → Y}
    (hφ : Measurable φ) {ε : ℝ} (hε : 0 < ε) (a : Shape) (ha : degree a ≤ D) :
    ∀ᶠ N : ℕ in atTop, shapeLaw Boundary.density a -
      (coarseRowCount (fun w : actualVarWordType Y D => signedProfile Prod.fst w.val)
        (typedFloor N (actualVarWordRates d D φ)) a : ℝ) /
          trueProjectedMacroM d N φ * Boundary.density < ε := by
  let α := Boundary.density
  let nA : ℕ → ℝ := fun N => (coarseRowCount
    (fun w : actualVarWordType Y D => signedProfile Prod.fst w.val)
    (typedFloor N (actualVarWordRates d D φ)) a : ℝ)
  let u : ℕ → ℝ := fun N => (trueProjectedMacroM d N φ : ℝ)
  let q := coarseRowMass (fun w : actualVarWordType Y D => signedProfile Prod.fst w.val)
    (actualVarWordRates d D φ) a
  have hA : Tendsto (fun N : ℕ => nA N / N) atTop (𝓝 q) :=
    actual_floor_profile_tendsto d D φ a
  have hU : Tendsto (fun N : ℕ => u N / N) atTop (𝓝 α) :=
    (actualProjected_population_limits d D hφ).2.1
  exact profile_ratio_eventual_margin Boundary.density_pos.ne' hε
    (actual_cut_profile_mass_ge d D hφ a ha) hA hU

/-- Re-express the public constructor's dependent isolate argument exactly. -/
abbrev ActualProfileSlack (d D N : ℕ) (φ : LiteralEdgeReport d → Y) : Prop :=
  let v := fun w : actualVarWordType Y D => w.val
  let C := positiveRoundedVariableCount N v exactClauseWord
    (actualVarWordRates d D φ) (actualClWordRates d φ)
  let p := Fintype.card (VariableRows C)
  p - fittingPopulation Boundary.density p (integerMacroCount (typedCeil N (actualClWordRates d φ))) ≤
    (Finset.univ.filter (fun x => varRowDegree C (appendedSingletonRows v) x = 0)).card

/-- Final positive-profile bridge. Fix d, φ, D and T before
varying the integer scale. This conclusion is on the literal factory
which accepts its own density-fit certificate. -/
theorem actualProjectedFactory_short_eventually
    (d D : ℕ) {φ : LiteralEdgeReport d → Y} (hφ : Measurable φ)
    {ε : ℝ} (hε : 0 < ε) (T : Finset Shape) (hDegree : ∀ a ∈ T, degree a ≤ D) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (hm : NeZero (integerMacroCount (typedCeil N (actualClWordRates d φ))))
        (hSlack : ActualProfileSlack d D N φ),
        letI := hm
        ∀ a ∈ T, 0 < degree a → ∀ᶠ t : ℕ in atTop,
          (fittedPaperFactoryOfActualProjection d D N hφ hSlack).short t a ≤ ε := by
  let L := fun N a => shapeLaw Boundary.density a -
    (coarseRowCount (fun w : actualVarWordType Y D => signedProfile Prod.fst w.val)
      (typedFloor N (actualVarWordRates d D φ)) a : ℝ) /
        trueProjectedMacroM d N φ * Boundary.density < ε
  have hM : ∀ᶠ N : ℕ in atTop, ∀ a ∈ T, L N a :=
    (eventually_all_finset T).mpr (fun a ha =>
      actual_floor_profile_margin d D hφ hε a (hDegree a ha))
  filter_upwards [hM] with N hN
  intro hm hSlack
  let := hm
  intro a ha hpos
  exact roundedFactory_short_of_floor N (fun w : actualVarWordType Y D => w.val) exactClauseWord
    (actualVarWordRates d D φ) (actualClWordRates d φ) (fun _ => ENNReal.toReal_nonneg)
    (fun _ => ENNReal.toReal_nonneg) (fun w => w.property)
    (actualFiniteProjectedRates_balance d D hφ) Boundary.density_pos hε hSlack
    Prod.fst a hpos (hN a ha)

/-- Select the actual integer scales with enough true isolates and the
finitely many desired positive-profile budgets simultaneously. The
result retains the actual constructor and proof data, not only its number
of clauses. This is still independent of open-graph repairs and reports. -/
theorem actualProjectedFactory_short_scales
    (d : ℕ) {φ : LiteralEdgeReport d → Y} (hφ : Measurable φ)
    {ε : ℝ} (hε : 0 < ε) (T : Finset Shape) :
    ∀ᶠ D : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∃ (hm : NeZero (integerMacroCount (typedCeil N (actualClWordRates d φ))))
        (hSlack : ActualProfileSlack d D N φ),
        letI := hm
        ∀ a ∈ T, 0 < degree a → ∀ᶠ t : ℕ in atTop,
          (fittedPaperFactoryOfActualProjection d D N hφ hSlack).short t a ≤ ε := by
  filter_upwards [actualProjectedFactory_scales d hφ, eventually_ge_atTop (T.sup degree)]
    with D hScale hD
  have hDegree : ∀ a ∈ T, degree a ≤ D := fun a ha =>
    (Finset.le_sup (f := degree) ha).trans hD
  filter_upwards [hScale, actualProjectedFactory_short_eventually d D hφ hε T hDegree]
    with N hN hShort
  let hm : NeZero (integerMacroCount (typedCeil N (actualClWordRates d φ))) :=
    ⟨hN.1.ne'⟩
  have hSlack : ActualProfileSlack d D N φ := by
    dsimp only [ActualProfileSlack]
    have hI := roundedIsolateRows_eq N (fun v : actualVarWordType Y D => v.val)
      exactClauseWord (actualVarWordRates d D φ) (actualClWordRates d φ)
    exact hN.2.trans_eq hI.symm
  exact ⟨hm,hSlack,hShort hm hSlack⟩

end ActualProjection

end Response.SATModel.CensusReturn

#print axioms Response.SATModel.CensusReturn.actualProjectedFactory_short_eventually
#print axioms Response.SATModel.CensusReturn.actualProjectedFactory_short_scales
