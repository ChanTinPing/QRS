module

public import TrueFourCycleNonincidentActualPrefixUnion
public import TrueFourCycleNonincidentCanonicalPrefixSpread
public import TrueFourCycleNonincidentAmbientRawPrefix
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline MeasureTheory Set Filter
open JSP960.BookPrivateCavity
open scoped Classical
noncomputable section

/-- The actual nonincident event budget on the original accepted prefix.
Only the isolated local paid fiber and timed overflow remain parameters;
raw rank failure and physical asserted-edge spread are obtained here. -/
theorem eventually_nonincident_actual_prefix_budget :
    ∀ᶠ n : ℕ in atTop,∀ {I : Type*} [Fintype I] (off : I)
      (T : Finset Offer) (g : Graph) (good : ℕ→Graph→Prop)
      (z : Offer) (seed : Finset Edge) (y cap steps : ℕ)
      (m₀ δ ell C θ O s : ℝ) (_hs : s≤2)
      (_hm : 0<m₀-3*(steps:ℝ)) (_hδ : 0≤δ) (_he : 0≤ell)
      (_track : InducedSpreadTracker T good cap steps n m₀ δ ell)
      (_hcanon : ∀ e∈g.toFinset,e.1<e.2)
      (_hsmall : inducedSpreadLoss cap n ((m₀-3*(steps:ℝ))/m₀) δ ell≤1)
      (_hcap : seed.card+3*nativeTerminalDepth n≤cap)
      (cfg : ∀ h : PrefixTrace steps,
        Option (NativeNonincidentCase I off z (host g h) seed y n)),
    let p := paddedPrefixDensity cap steps n m₀ δ ell
    let k := nativeTerminalDepth n
    let Q := prefixLaw T steps g
    let ν : Measure (ClockWithout off→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let ok (h : PrefixTrace steps) : Bool := decide (traceGood good 0 g h)
    let high (h : PrefixTrace steps) := {x : ClockWithout off→ℝ | ok h=true ∧
      ∃ K,cfg h=some K ∧ nativeTerminalClockGate k (K.localTape x) ∧
      40≤nativeTerminalFourExtra K.init K.label K.pivot k k K.e K.f (K.localTape x)}
    let bad (h : PrefixTrace steps) := {x : ClockWithout off→ℝ | ok h=true ∧
      ∃ K,cfg h=some K ∧ nativeCutoffDiscrepant K.label K.pivot (K.localTape x) s K.e}
    0≤p → p≤1 → 1≤(n:ℝ)*p^2 → 1≤C → 0≤θ →
    (∀ h∈Q.outcomes, ∀ K,cfg h=some K → K.os.toFinset.card≤n^3 ∧
      ∀ e,(incidence K.os.toFinset e).card≤sharedUpperRows n) →
    mixedClockMass Q (fun _=>ν) high≤O →
    (∀ ℓ b,ℓ≤k → b≤80 → b≤ℓ → ∀ c : NonincidentPaidCode n ℓ b 1520,
      ∀ h∈Q.outcomes,∀ K,cfg h=some K →
      (ν {x | K.localTape x∈nonincidentCanonicalFiber K.init K.label K.pivot k k 38
          (faceVerts z∪{y}).toList c}).toReal≤C^c.2.val.card*θ^ℓ/(ℓ.factorial:ℝ)) →
    mixedClockMass Q (fun _=>ν) bad≤4*(n:ℝ)^(-20:ℝ)+O+
      81*((1521*(k+1)^1520:ℕ):ℝ)*((k+4:ℕ):ℝ)^160*
        p^(seed.card+1)*C^1520*Real.exp (3*((n:ℝ)*p^2)*θ) := by
  classical
  filter_upwards [eventually_nonincident_ambient_raw_prefix,
    eventually_ge_atTop (1:ℕ)] with n hRaw hn
  intro I hI off T g good z seed y cap steps m₀ δ ell C θ O s hs hm hδ he track
    hcanon hsmall hcap cfg p k Q ν ok high bad hp hp₁ hD hC hθ hCard hHigh hPaid
  refine actual_nonincident_prefix_three_case_budget Q off z seed y n k k (host g) ok cfg s hs
    p C θ (4*(n:ℝ)^(-20:ℝ)) O hp hp₁ hC hθ hD ?_ hHigh ?_ hPaid
  · exact hRaw Q off z seed y (host g) ok cfg hCard
  · intro ℓ b hℓ _ _ c
    exact actual_nonincident_canonical_prefix_spread T g good n cap steps k
      (by omega) hm hδ he track hcanon hsmall z seed y hcap ℓ b hℓ c

#print axioms eventually_nonincident_actual_prefix_budget
end
end JSP960.TrueFourCycle
