module

public import SATEnergyOrdinaryRoundedRows
public import SATEnergyOrdinarySignedCutoff
public import SATEnergyFiniteWordInventoryRound
@[expose] public section

/-! Group the true finite-word frequencies into the signed-degree census.
Projection into the bounded alphabet and grouping are lossless at this level. -/

noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory Finset Set
namespace Response.SATModel.CensusReturn

open EnergyBridge

variable {X : Type} [MeasurableSpace X] [Fintype X] [MeasurableSingletonClass X]

theorem coarse_boundedWord_signedProfile_mass (μ : Measure (CountedReport X)) [IsFiniteMeasure μ]
    (D : ℕ) (hD : ∀ᵐ w ∂μ, w.1 ≤ D) (s : X → Bool) (a : Bool → ℕ) :
    coarseRowMass (fun w : BoundedWord X D => signedProfile s w.val)
      (boundedWordFrequency μ D) a = (μ {w | signedProfile s w = a}).toReal := by
  let S := {w : CountedReport X | signedProfile s w = a}
  let T := Finset.univ.filter (fun w : BoundedWord X D => signedProfile s w.val = a)
  let _ : MeasurableSingletonClass (CountedReport X) := countedReport_singleton
  have hS : MeasurableSet S := (Set.to_countable S).measurableSet
  have hT : (⋃ w ∈ T, ({w} : Set (BoundedWord X D))) = Subtype.val ⁻¹' S := by
    ext w
    simp [S,T]
  have hd : Set.PairwiseDisjoint (↑T : Set (BoundedWord X D)) (fun w => ({w} : Set (BoundedWord X D))) := by
    intro x _ y _ h
    exact Set.disjoint_singleton.mpr h
  have hh := measureReal_biUnion_finset (μ := boundedWordLaw μ D)
    hd (fun w _ => measurableSet_singleton w)
  calc
    _ = ∑ w ∈ T, (boundedWordLaw μ D).real {w} := by
      unfold coarseRowMass boundedWordFrequency
      apply Finset.sum_congr
      · ext w
        simp [T]
      · intro _ _
        rfl
    _ = (μ S).toReal := by
      rw [← hh, hT]
      change ((boundedWordLaw μ D) (Subtype.val ⁻¹' S)).toReal = (μ S).toReal
      rw [← Measure.map_apply measurable_subtypeVal hS, boundedWordLaw_push μ D hD]


/-- The size-biased tail is the only extra mass created by the cutoff,
so the actual finite word inventory can use ordinary real masses. -/
theorem splitLargeWordLaw_finite_of_tail (μ : Measure (CountedReport X)) [IsFiniteMeasure μ]
    (D : ℕ) (hTail : largeWordSocketBudget μ D ≠ ∞) :
    IsFiniteMeasure (splitLargeWordLaw μ D) := by
  constructor
  apply lt_of_le_of_lt (splitLargeWordLaw_count_le μ D)
  exact lt_top_iff_ne_top.mpr (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _,hTail⟩)

theorem coarse_split_boundedWord_signedProfile_mass (μ : Measure (CountedReport X)) [IsFiniteMeasure μ]
    (D : ℕ) (hTail : largeWordSocketBudget μ D ≠ ∞) (s : X → Bool) (a : Bool → ℕ) :
    coarseRowMass (fun w : BoundedWord X (max D 1) => signedProfile s w.val)
      (boundedWordFrequency (splitLargeWordLaw μ D) (max D 1)) a =
      ((splitLargeWordLaw μ D) {w | signedProfile s w = a}).toReal := by
  let : IsFiniteMeasure (splitLargeWordLaw μ D) := splitLargeWordLaw_finite_of_tail μ D hTail
  exact coarse_boundedWord_signedProfile_mass (splitLargeWordLaw μ D) (max D 1)
    (splitLargeWordLaw_ae_degree μ D) s a

end Response.SATModel.CensusReturn

#print axioms Response.SATModel.CensusReturn.coarse_boundedWord_signedProfile_mass

#print axioms Response.SATModel.CensusReturn.coarse_split_boundedWord_signedProfile_mass
