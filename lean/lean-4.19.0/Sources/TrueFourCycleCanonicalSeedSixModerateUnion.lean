module

public import TrueFourCycleCanonicalSeedSixModerate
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

theorem mixedClockMass_finite_iUnion_le {H I : Type*} {X : H → Type*}
    [Fintype I] [∀ h,MeasurableSpace (X h)] (P : OutcomeLaw H) (ν : ∀ h,Measure (X h))
    (hν : ∀ h,IsFiniteMeasure (ν h)) (A : I → ∀ h,Set (X h)) :
    mixedClockMass P ν (fun h => ⋃ i,A i h) ≤ ∑ i,mixedClockMass P ν (A i) := by
  classical
  unfold mixedClockMass
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun h hh => ?_
  rw [←Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (P.weight_nonneg h hh)
  have hMs := measure_iUnion_le (μ:=ν h) (fun i => A i h)
  rw [tsum_fintype] at hMs
  have hFin (i : I) (_ : i∈Finset.univ) : ν h (A i h) ≠ ⊤ := by
    letI := hν h
    exact measure_ne_top (ν h) _
  have hTop : (∑ i,ν h (A i h))≠⊤ := ENNReal.sum_ne_top.mpr hFin
  rw [←ENNReal.toReal_sum hFin]
  exact ENNReal.toReal_mono hTop hMs

def nativeSeedModerateMass (n : ℕ) (T : Offer)
    (roots : Fin 3 → {e // e∈faceEdges T}) (horizons : Fin 3→ℝ) : ℝ :=
  let all := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let steps := lowerCommonSteps n
  let good := nativeC4Strong n
  let os (h : PrefixTrace steps) := seedDisabledCatalog all (host g h) T
  ∑ p : ↑all, mixedClockMass (prefixLaw all steps g)
    (fun h => (PriorityClockLaw.clockMeasure clockMeasure :
        Measure (OfferType (os h) × Fin 2→ℝ)))
    (fun h => ⋃ j : Fin 41, {x | 2≤j.val ∧ traceGood good 0 g h ∧
      x ∈ nativeSeedSixModerate n all (host g h) T p.val roots horizons j.val})

theorem eventually_native_seed_moderate_mass :
    ∀ᶠ n : ℕ in atTop,∀ (T : Offer) (roots : Fin 3 → {e // e∈faceEdges T})
      (horizons : Fin 3→ℝ),nativeSeedModerateMass n T roots horizons ≤ 41*(n:ℝ)^(-9/4:ℝ) := by
  have hFin : ∀ j : Fin 41, ∀ᶠ n : ℕ in atTop, 2≤j.val →
      ∀ (T : Offer) (roots : Fin 3 → {e // e∈faceEdges T}) (horizons : Fin 3→ℝ),
      let all := physicalCompleteOffers n
      let g := physicalCompleteGraph n
      let steps := lowerCommonSteps n
      let good := nativeC4Strong n
      let os (h : PrefixTrace steps) := seedDisabledCatalog all (host g h) T
      (∑ p : ↑all, mixedClockMass (prefixLaw all steps g)
        (fun h => (PriorityClockLaw.clockMeasure clockMeasure :
           Measure (OfferType (os h) × Fin 2→ℝ)))
        (fun h => {x | traceGood good 0 g h ∧
          x ∈ nativeSeedSixModerate n all (host g h) T p.val roots horizons j.val})) ≤ (n:ℝ)^(-9/4:ℝ) := by
    intro j
    by_cases hj : 2≤j.val
    · exact (eventually_canonical_native_seed_six_moderate j.val hj (by omega)).mono (fun _ h _ => h)
    · exact Eventually.of_forall (fun _ ht => (hj ht).elim)
  filter_upwards [Filter.eventually_all.mpr hFin] with n hJ
  intro T roots horizons
  let all := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let steps := lowerCommonSteps n
  let Q := prefixLaw all steps g
  let good := nativeC4Strong n
  let os (h : PrefixTrace steps) := seedDisabledCatalog all (host g h) T
  let ν (h : PrefixTrace steps) : Measure (OfferType (os h)×Fin 2→ℝ) :=
    PriorityClockLaw.clockMeasure clockMeasure
  let A (p : ↑all) (j : Fin 41) (h : PrefixTrace steps) : Set (OfferType (os h)×Fin 2→ℝ) :=
    {x | 2≤j.val ∧ traceGood good 0 g h ∧
      x ∈ nativeSeedSixModerate n all (host g h) T p.val roots horizons j.val}
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  have hν (h : PrefixTrace steps) : IsFiniteMeasure (ν h) := by
    unfold ν PriorityClockLaw.clockMeasure
    infer_instance
  have hEach (j : Fin 41) : (∑ p,mixedClockMass Q ν (A p j))≤(n:ℝ)^(-9/4:ℝ) := by
    by_cases hj : 2≤j.val
    · simpa only [A,hj,true_and] using hJ j hj T roots horizons
    · simp [A,hj,mixedClockMass,Real.rpow_nonneg]
  change (∑ p,mixedClockMass Q ν (fun h => ⋃ i,A p i h))≤_
  calc
    _ ≤ ∑ p, ∑ j, mixedClockMass Q ν (A p j) :=
      Finset.sum_le_sum fun p _ => mixedClockMass_finite_iUnion_le Q ν hν (A p)
    _ = ∑ j, ∑ p, mixedClockMass Q ν (A p j) := Finset.sum_comm
    _ ≤ ∑ _ : Fin 41,(n:ℝ)^(-9/4:ℝ) := Finset.sum_le_sum (fun j _ => hEach j)
    _ = _ := by simp

theorem eventually_native_seed_moderate_mass_all :
    ∀ᶠ n : ℕ in atTop,
      ∀ (roots : ∀ T : Offer,Fin 3 → {e // e∈faceEdges T}) (horizons : Offer→Fin 3→ℝ),
      (∑ T ∈ physicalCompleteOffers n,nativeSeedModerateMass n T (roots T) (horizons T)) ≤
        41*(n:ℝ)^(3/4:ℝ) := by
  filter_upwards [eventually_native_seed_moderate_mass,eventually_ge_atTop (1:ℕ)] with n hM hn
  intro roots horizons
  have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hCard := completeTriangleRoster_card n
  have hCR : ((physicalCompleteOffers n).card:ℝ)≤(n:ℝ)^3 := by exact_mod_cast hCard
  calc
    _ ≤ ∑ _∈physicalCompleteOffers n,41*(n:ℝ)^(-9/4:ℝ) :=
      Finset.sum_le_sum (fun T _ => hM T (roots T) (horizons T))
    _ = ((physicalCompleteOffers n).card:ℝ)*(41*(n:ℝ)^(-9/4:ℝ)) := by simp
    _ ≤ (n:ℝ)^3*(41*(n:ℝ)^(-9/4:ℝ)) :=
      mul_le_mul_of_nonneg_right hCR (by positivity)
    _ = _ := by rw [mul_left_comm,←Real.rpow_natCast,←Real.rpow_add hN]; congr 2; norm_num

end
end JSP960.TrueFourCycle

