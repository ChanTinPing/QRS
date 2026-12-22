module

-- Uncompiled: exact same accepted prefix, one additional edge and two-root pair witness.
public import TrueFourCycleAdjacentOneExcessScalar
public import TrueFourCycleSharedPaddedCorridor
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.OffPathEnvelope JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Filter MeasureTheory
open scoped Classical Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem eventually_adjacent_native_paid_first_excess_cell_rate :
    ∀ᶠ n : ℕ in atTop,
      let T := physicalCompleteOffers n
      let g := physicalCompleteGraph n
      let H := lowerCommonSteps n
      let k := nativeTerminalDepth n
      let width := nativeTerminalWidth n
      let δ := (n:ℝ)^(-nativeC4CutA)
      let p := paddedPrefixDensity width H n (lowerCommonM₀ n) δ (lowerCommonEll n)
      ∀ (seen : Finset ℕ), seen.card≤4 →
      ∀ (seed : Finset Edge), 0<seed.card → seen.card≤2*seed.card → seed.card≤16 →
      (∀ e∈seed,e.2∈seen) →
      ∀ (s : ℕ), s≤4 → ∀ (rim : Fin s→Edge), (∀ i,rim i∈seed) →
      ∀ _fallback : Fin (s+s),
      let os (h : PrefixTrace H) := higherOffNativeRoster T (host g h) seen
      let ini (h : PrefixTrace H) := higher_off_native_roster_eligible T (host g h) seen
      let root (h : PrefixTrace H) (i : Fin s) : Call Unit (host g h) (os h) k :=
        higherOffNativeSingleton k (rim i)
      let X (h : PrefixTrace H) := OfferType (os h)×Fin (s+1)→ℝ
      let A (h : PrefixTrace H) : Set (X h) := {x |
        traceGood (nativeC4Strong n) 0 g h ∧ higherOffActualForecastGood n (host g h)=true ∧
        seed=within seen (host g h).toFinset ∧ higherOffTerminalClockGate k x ∧
        1≤(extraSnapshot (actualPresentation Unit (host g h) (os h) k (ini h)) seed seen
          (mixedTrace (actualPresentation Unit (host g h) (os h) k (ini h))
            k (higherOffPhysicalJobs (root h) x))).card}
      mixedClockMass (prefixLaw T H g) (fun h=>(PriorityClockLaw.clockMeasure clockMeasure :
        Measure (X h))) A ≤ (n:ℝ)^(113/100:ℝ)*p^(seed.card+3) := by
  filter_upwards [eventually_adjacent_native_paid_first_excess_cell,eventually_higher_off_scalar_cut_gates,
    eventually_higher_off_fixed_profile_constant_absorbs,eventually_ge_atTop (1:ℕ)]
    with n hSeries hGate hAbs hn
  intro T g H k width δ p seen hSeen seed hSeedPos hInitial hSize hSeedEnds s hs rim hRim fallback os ini root X A
  let d := lowerCommonD n
  let eta := 3*(n:ℝ)^(-nativeC4CutA/4)
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  obtain ⟨hd,⟨hp0,_⟩,he,hR,hLog⟩ := hGate
  have hs8 : s+s≤8 := by omega
  have hS := hSeries seen hSeen seed hSeedPos hInitial hSize hSeedEnds s hs rim hRim fallback
  have hP := adjacent_first_excess_profile_rate (p:=p) (eta:=eta) (d:=d) (n:=(n:ℝ))
    seed.card (s+s) hn' hd hp0 hSize hs8 he hR hLog hAbs
  apply hS.trans
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using! hP

#print axioms eventually_adjacent_native_paid_first_excess_cell_rate
end
end JSP960.TrueFourCycle
