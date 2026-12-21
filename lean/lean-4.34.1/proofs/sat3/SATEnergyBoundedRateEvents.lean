module

public import SATEnergyFiniteWordInventoryRound
@[expose] public section

/-! Finite bounded-word rates sum to the genuine underlying event mass.
This counts rounded macro populations and the isolated class without
replacing the actual rooted law by an iid word model. -/

noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory Finset Set Filter
namespace Response.SATModel.CensusReturn

open EnergyBridge

variable {X : Type} [MeasurableSpace X] [Fintype X] [MeasurableSingletonClass X]

theorem boundedWordRates_event (μ : Measure (CountedReport X)) [IsFiniteMeasure μ]
    (D : ℕ) (hD : ∀ᵐ w ∂μ, w.1 ≤ D) (P : CountedReport X → Prop) [DecidablePred P] :
    (∑ w ∈ Finset.univ.filter (fun w : BoundedWord X D => P w.val), boundedWordFrequency μ D w) =
      (μ {w | P w}).toReal := by
  let S := {w : CountedReport X | P w}
  let T := Finset.univ.filter (fun w : BoundedWord X D => P w.val)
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
      unfold boundedWordFrequency
      apply Finset.sum_congr
      · ext w
        simp [T]
      · intro _ _
        rfl
    _ = (μ S).toReal := by
      rw [← hh,hT]
      change ((boundedWordLaw μ D) (Subtype.val ⁻¹' S)).toReal = (μ S).toReal
      rw [← Measure.map_apply measurable_subtypeVal hS,boundedWordLaw_push μ D hD]

theorem boundedWordRates_total (μ : Measure (CountedReport X)) [IsFiniteMeasure μ]
    (D : ℕ) (hD : ∀ᵐ w ∂μ, w.1 ≤ D) :
    (∑ w : BoundedWord X D, boundedWordFrequency μ D w) = (μ Set.univ).toReal := by
  simpa using boundedWordRates_event μ D hD (fun _ => True)

end Response.SATModel.CensusReturn

#print axioms Response.SATModel.CensusReturn.boundedWordRates_event
