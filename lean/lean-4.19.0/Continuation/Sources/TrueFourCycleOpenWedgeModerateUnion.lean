module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeModerateNative
public import TrueFourCycleCanonicalSeedSixModerateUnion
@[expose] public section

/-! Summed moderate diagnostics on the genuine original triangle pool.
The interval j∈[2,40] is simultaneous and its finite union loses only
an absolute constant, not a factor depending on the representation. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.PrefixExpectation
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity MeasureTheory Filter
open scoped BigOperators Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def nativeOpenWedgeSeedModerateMass (n : ℕ) (T : Offer) (fake : Edge)
    (roots : Fin 3 → {e // e∈faceEdges T}) (horizons : Fin 3→ℝ) : ℝ :=
  let all := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let steps := lowerCommonSteps n
  let good := nativeC4Strong n
  let os (h : PrefixTrace steps) := seedDisabledCatalog all (host g h) T
  ∑ p : ↑all, mixedClockMass (prefixLaw all steps g)
    (fun h => (PriorityClockLaw.clockMeasure clockMeasure :
        Measure (OfferType (os h) × Fin 2→ℝ)))
    (fun h => ⋃ j : Fin 40, {x | 2≤j.val ∧ traceGood good 0 g h ∧
      x ∈ nativeOpenWedgeSeedSixModerate n all (host g h) T p.val fake roots horizons j.val})

theorem eventually_native_open_wedge_seed_moderate_mass :
    ∀ᶠ n : ℕ in atTop,∀ (T : Offer) (fake : Edge) (_hf : fake.1<fake.2) (_hfn : fake.2<n) (roots : Fin 3 → {e // e∈faceEdges T})
      (horizons : Fin 3→ℝ),nativeOpenWedgeSeedModerateMass n T fake roots horizons ≤ 40*(n:ℝ)^(-7/4:ℝ) := by
  have hFin : ∀ j : Fin 40, ∀ᶠ n : ℕ in atTop, 2≤j.val →
      ∀ (T : Offer) (fake : Edge) (hf : fake.1<fake.2) (hfn : fake.2<n) (roots : Fin 3 → {e // e∈faceEdges T}) (horizons : Fin 3→ℝ),
      let all := physicalCompleteOffers n
      let g := physicalCompleteGraph n
      let steps := lowerCommonSteps n
      let good := nativeC4Strong n
      let os (h : PrefixTrace steps) := seedDisabledCatalog all (host g h) T
      (∑ p : ↑all, mixedClockMass (prefixLaw all steps g)
        (fun h => (PriorityClockLaw.clockMeasure clockMeasure :
           Measure (OfferType (os h) × Fin 2→ℝ)))
        (fun h => {x | traceGood good 0 g h ∧
          x ∈ nativeOpenWedgeSeedSixModerate n all (host g h) T p.val fake roots horizons j.val})) ≤ (n:ℝ)^(-7/4:ℝ) := by
    intro j
    by_cases hj : 2≤j.val
    · exact (eventually_canonical_native_open_wedge_seed_six_moderate j.val hj (by omega)).mono (fun _ h _ => h)
    · exact Eventually.of_forall (fun _ ht => (hj ht).elim)
  filter_upwards [Filter.eventually_all.mpr hFin] with n hJ
  intro T fake hf hfn roots horizons
  let all := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let steps := lowerCommonSteps n
  let Q := prefixLaw all steps g
  let good := nativeC4Strong n
  let os (h : PrefixTrace steps) := seedDisabledCatalog all (host g h) T
  let ν (h : PrefixTrace steps) : Measure (OfferType (os h)×Fin 2→ℝ) :=
    PriorityClockLaw.clockMeasure clockMeasure
  let A (p : ↑all) (j : Fin 40) (h : PrefixTrace steps) : Set (OfferType (os h)×Fin 2→ℝ) :=
    {x | 2≤j.val ∧ traceGood good 0 g h ∧
      x ∈ nativeOpenWedgeSeedSixModerate n all (host g h) T p.val fake roots horizons j.val}
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  have hν (h : PrefixTrace steps) : IsFiniteMeasure (ν h) := by
    unfold ν PriorityClockLaw.clockMeasure
    infer_instance
  have hEach (j : Fin 40) : (∑ p,mixedClockMass Q ν (A p j))≤(n:ℝ)^(-7/4:ℝ) := by
    by_cases hj : 2≤j.val
    · simpa only [A,hj,true_and] using hJ j hj T fake hf hfn roots horizons
    · simp [A,hj,mixedClockMass,Real.rpow_nonneg]
  change (∑ p,mixedClockMass Q ν (fun h => ⋃ i,A p i h))≤_
  calc
    _ ≤ ∑ p, ∑ j, mixedClockMass Q ν (A p j) :=
      Finset.sum_le_sum fun p _ => mixedClockMass_finite_iUnion_le Q ν hν (A p)
    _ = ∑ j, ∑ p, mixedClockMass Q ν (A p j) := Finset.sum_comm
    _ ≤ ∑ _ : Fin 40,(n:ℝ)^(-7/4:ℝ) := Finset.sum_le_sum (fun j _ => hEach j)
    _ = _ := by simp

end
end JSP960.TrueFourCycle
