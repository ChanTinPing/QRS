module

public import TrueFourCycleDecodedMarkedSeries
public import BookJointSurvivalPaddedPrefixSpread
@[expose] public section

/-! The absolute marked price uses the same stopped accepted-prefix
law as the actual triangle-removal chain, not a product graph prefix.
Only realizable vertex/edge supports of the finite cutoff are priced. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.PrefixExpectation JSP960.BookSingleSurvival.AnnealFixed
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity MeasureTheory
open scoped BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

set_option maxHeartbeats 1800000 in
theorem guarded_padded_prefix_marked_clock_series
    {I : Type*} [Fintype I] (T : Finset Offer) (g : Graph)
    (good : ℕ → Graph → Prop) (steps cap : ℕ)
    {nn m₀ δ ell : ℝ}
    (hn : 0 < nn) (hm : 0 < m₀-3*(steps:ℝ)) (hδ : 0 ≤ δ) (he : 0 ≤ ell)
    (hTracker : InducedSpreadTracker T good cap steps nn m₀ δ ell)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2)
    (hSmall : inducedSpreadLoss cap nn ((m₀-3*(steps:ℝ))/m₀) δ ell ≤ 1)
    (seed : Finset Edge) (seen : Finset ℕ) (B D n j c J W M : ℕ)
    (hCap : seed.card+j+2*M ≤ cap)
    (os : PrefixTrace steps → List Offer) (target : I ↪ Offer)
    (fallback : Fin J) (replica : PrefixTrace steps → Offer → Fin J → Offer → Fin W)
    (A : I → (h : PrefixTrace steps) → Set (OfferType (os h) × Fin W → ℝ))
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    let prefixes := prefixLaw T steps g
    let host := host g
    let guard := fun h => decide (traceGood good 0 g h)
    let p := paddedPrefixDensity cap steps nn m₀ δ ell
    (∀ i h, h ∈ prefixes.outcomes → ∀ x ∈ A i h, guard h = true ∧
      ∃ (b : Fin M) (code : StampedMixedShape n seed.card b.val j c J)
        (S : DecodedMixedStamp b.val),
        decodeMixedStamp seed seen code = some S ∧ S.pivot = target i ∧
        (S.shape.decodedScaffold seed S.extras).card = seed.card+j+2*b.val ∧
        S.shape.decodedScaffold seed S.extras ⊆ (host h).toFinset ∧
        x ∈ stampedMixedEvent (g := host h) seed seen B D fallback (replica h) code ∧
        (PriorityClockLaw.clockMeasure clockMeasure
          (stampedMixedEvent (g := host h) (os := os h) seed seen B D fallback (replica h) code)).toReal ≤
          β*α^b.val/(b.val.factorial : ℝ)) →
    let E := (2*c+2)*j+2
    let R : ℝ := (seed.card+j+1 : ℕ)
    let N : ℝ := (27^3*n*J : ℕ)
    (∑ i, mixedClockMass prefixes (fun h =>
        (PriorityClockLaw.clockMeasure clockMeasure : Measure (OfferType (os h) × Fin W → ℝ))) (A i)) ≤
      (β*p^(seed.card+j)*((27^c)^j*2^E : ℕ)) *
      (R^E*(E.factorial : ℝ)*Real.exp 1*Real.exp (Real.exp 1*(N*p^2*α))) := by
  intro prefixes host guard p hWitness
  have hh : 0 < m₀ := by linarith [Nat.cast_nonneg (α:=ℝ) steps]
  have hp : 0 ≤ p := by
    dsimp only [p,paddedPrefixDensity]
    positivity
  have hs (C : Finset Edge) (hC : C.card ≤ seed.card+j+2*M) :
      prob prefixes (fun h => guard h && decide (C ⊆ (host h).toFinset)) ≤ 1*p^C.card := by
    simpa only [one_mul,bareSeed,host,prefixes,guard,p] using
      (prefix_induced_spread_padded T g good cap steps hn hm hδ he hTracker hCanon hSmall
        C (hC.trans hCap))
  simpa only [mul_assoc,one_mul] using
    decoded_absolute_marked_clock_series prefixes host os target guard seed seen B D n j c J W M
      fallback replica A hp hα zero_le_one hβ hs hWitness

end
end JSP960.TrueFourCycle
