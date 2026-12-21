module

public import TrueFourCycleDecodedCappedMixedSeries
public import BookJointSurvivalPaddedPrefixSpread
@[expose] public section

/-! Capped mixed high-excess survival is averaged against the same
true accepted prefix used by the complete marked packets. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.PrefixExpectation JSP960.BookSingleSurvival.AnnealFixed
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity MeasureTheory
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

set_option maxHeartbeats 1700000 in
theorem guarded_padded_prefix_capped_mixed_clock_series
    (T : Finset Offer) (g : Graph) (good : ℕ → Graph → Prop) (steps cap : ℕ)
    {nn m₀ δ ell : ℝ}
    (hn : 0 < nn) (hm : 0 < m₀-3*(steps:ℝ)) (hδ : 0 ≤ δ) (he : 0 ≤ ell)
    (hTracker : InducedSpreadTracker T good cap steps nn m₀ δ ell)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2)
    (hSmall : inducedSpreadLoss cap nn ((m₀-3*(steps:ℝ))/m₀) δ ell ≤ 1)
    (seed : Finset Edge) (seen : Finset ℕ) (B D n q C J W M : ℕ) (hCap : seed.card+q+2*M ≤ cap)
    (os : PrefixTrace steps → List Offer)
    (fallback : Fin J) (replica : PrefixTrace steps → Fin J → Offer → Fin W)
    (A : (h : PrefixTrace steps) → Set (OfferType (os h) × Fin W → ℝ))
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    let prefixes := prefixLaw T steps g
    let host := host g
    let guard := fun h => decide (traceGood good 0 g h)
    let p := paddedPrefixDensity cap steps nn m₀ δ ell
    (∀ h, h ∈ prefixes.outcomes → ∀ x ∈ A h, guard h = true ∧
      ∃ (b : Fin M) (j : Fin (q+1))
        (code : CappedMixedShape n seed.card b.val j.val (q-j.val) C J)
        (S : DecodedCappedMixed b.val),
        decodeCappedMixed seed seen code = some S ∧
        S.support.card = seed.card+q+2*(b.val+1) ∧ S.support ⊆ (host h).toFinset ∧
        x ∈ cappedMixedEvent (g := host h) seed seen B D fallback (replica h) code ∧
        (PriorityClockLaw.clockMeasure clockMeasure
          (cappedMixedEvent (g := host h) (os := os h) seed seen B D fallback (replica h) code)).toReal ≤
          β*α^b.val/(b.val.factorial : ℝ)) →
    let r := seed.card
    let E := 2*q+C+1
    let R : ℝ := (r+q+1 : ℕ)
    let N : ℝ := (27^3*n*J : ℕ)
    let A₀ : ℝ := ((q+1)*n*27^C*(r+q+1)^C*2^E : ℕ)
    mixedClockMass prefixes (fun h =>
        (PriorityClockLaw.clockMeasure clockMeasure : Measure (OfferType (os h) × Fin W → ℝ))) A ≤
      (β*p^(r+q+2)*A₀)*(R^E*(E.factorial : ℝ)*Real.exp 1*Real.exp (Real.exp 1*(N*p^2*α))) := by
  intro prefixes host guard p hWitness
  have hh : 0 < m₀ := by linarith [Nat.cast_nonneg (α:=ℝ) steps]
  have hp : 0 ≤ p := by dsimp [p,paddedPrefixDensity]; positivity
  have hs (X : Finset Edge) (hX : X.card ≤ seed.card+q+2*M) :
      prob prefixes (fun h => guard h && decide (X ⊆ (host h).toFinset)) ≤ 1*p^X.card := by
    simpa only [one_mul,bareSeed,host,prefixes,guard,p] using
      (prefix_induced_spread_padded T g good cap steps hn hm hδ he hTracker hCanon hSmall X
        (hX.trans hCap))
  simpa only [one_mul] using decoded_capped_mixed_clock_series prefixes host os guard seed seen
    B D n q C J W M fallback replica A hp hα zero_le_one hβ hs hWitness

end
end JSP960.TrueFourCycle
