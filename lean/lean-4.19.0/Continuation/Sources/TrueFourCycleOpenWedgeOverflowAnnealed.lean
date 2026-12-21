module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeExcessHost
public import TrueFourCycleActualSixOverflowAnnealed
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.OffPathEnvelope JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.PrefixExpectation
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival.AnnealFixed
open JSP960.BookPrivateCavity MeasureTheory
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

set_option maxHeartbeats 2100000 in
theorem actual_open_wedge_six_overflow_against_accepted_prefix
    {Root : Type*}
    (T : Finset Offer) (g : Graph) (good : ℕ → Graph → Prop) (steps cap : ℕ)
    {nn m₀ δ ell : ℝ}
    (hn : 0 < nn) (hm : 0 < m₀-3*(steps:ℝ)) (hδ : 0 ≤ δ) (he : 0 ≤ ell)
    (hTracker : InducedSpreadTracker T good cap steps nn m₀ δ ell)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2)
    (hSmall : inducedSpreadLoss cap nn ((m₀-3*(steps:ℝ))/m₀) δ ell ≤ 1)
    (hP : 0 < paddedPrefixDensity cap steps nn m₀ δ ell)
    (hP' : paddedPrefixDensity cap steps nn m₀ δ ell ≤ 1)
    (fake : Edge) (B D n a : ℕ) (seed : Finset Edge) (seen : Finset ℕ)
    (hThree : seed.card = 3) (hInitial : seen.card ≤ 2*seed.card)
    (hSparse : ∀ U, (within U seed).card ≤ a*U.card)
    (os : PrefixTrace steps → List Offer)
    {d eta : ℝ} (hd : 0 < d) (hEta : 0 ≤ eta)
    (cfg : ∀ h, Option (ActualOpenWedgeSixHost Root (fake::host g h) (os h) B D n a seed seen d eta))
    (hCap : seed.card+40+2*(2*((2*a+15)*40)*(6*D)+1) ≤ cap) :
    let clock (h : PrefixTrace steps) : Measure (OfferType (os h) × Fin 2 → ℝ) :=
      PriorityClockLaw.clockMeasure clockMeasure
    let A (h : PrefixTrace steps) : Set (OfferType (os h) × Fin 2 → ℝ) :=
      {x | traceGood good 0 g h ∧ ∃ S, cfg h = some S ∧ actualOpenWedgeSixOverflow S x}
    let p := paddedPrefixDensity cap steps nn m₀ δ ell
    let C := (2*a+15)*40
    let α := ((2*C*6 : ℕ):ℝ)*((1+eta)^2*timeBudget d)
    let β := (1+2*d)^(4*C)
    let E := 2*40+C+1
    let R : ℝ := (seed.card+40+1 : ℕ)
    let N : ℝ := (27^3*n*6 : ℕ)
    let A₀ : ℝ := ((40+1)*n*27^C*(seed.card+40+1)^C*2^E : ℕ)
    mixedClockMass (prefixLaw T steps g) clock A ≤
      (p⁻¹*β*p^(seed.card+40+2)*A₀)*(R^E*(E.factorial : ℝ)*Real.exp 1*Real.exp (Real.exp 1*(N*p^2*α))) := by
  intro clock A p C α β E R N A₀
  have hα : 0 ≤ α := by
    dsimp [α]
    unfold timeBudget
    exact mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (sq_nonneg _) (div_nonneg (Real.log_nonneg (by linarith)) (by positivity)))
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  let Q := prefixLaw T steps g
  let good' (h : PrefixTrace steps) : Bool := decide (traceGood good 0 g h)
  have hPrice (X : Finset Edge) (hX : X.card≤cap) :
      prob Q (fun h=>good' h && decide (X⊆(fake::host g h).toFinset))≤
        p⁻¹*p^X.card := by
    apply one_fake_spread_loss Q (host g) good' fake cap p hP hP' _ X hX
    intro S hS
    simpa only [Q,good',p] using
      prefix_induced_spread_padded T g good cap steps hn hm hδ he hTracker hCanon hSmall S hS
  let replica (h : PrefixTrace steps) : Fin 6 → Offer → Fin 2 :=
    match cfg h with
    | none => fun _ _ => 0
    | some S => sixBracePick S.label S.pivot
  apply decoded_capped_mixed_clock_series Q (fun h=>fake::host g h) os good' seed seen
    B D n 40 C 6 2 (2*C*(6*D)+1) 0 replica A hP.le hα (inv_nonneg.mpr hP.le) hβ
    (fun X hX=>hPrice X (hX.trans hCap))
  intro h _ x hx
  obtain ⟨hg,S,hCfg,hX,hRaw,hCross⟩ := hx
  refine ⟨decide_eq_true hg,?_⟩
  have hr : replica h = sixBracePick S.label S.pivot := by simp [replica,hCfg]
  rw [hr]
  exact actual_six_brace_high_excess_real_parent_decoded_witness S.init S.label S.pivot x hX S.a S.b S.c
    S.t₁ S.t₂ S.t₃ D seen S.aCovers S.bCovers S.cCovers S.aParent S.bParent S.cParent
    S.aDepth S.bDepth S.cDepth S.canonical seed S.seedInside hThree S.enabled S.aSeed
    S.bSeed S.cSeed S.offers S.offersComplete hRaw n a hSparse hInitial S.bound hd hEta S.localPrice hCross

end
end JSP960.TrueFourCycle
