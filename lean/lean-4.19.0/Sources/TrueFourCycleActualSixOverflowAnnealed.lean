module

public import TrueFourCycleActualSixCapped
public import TrueFourCycleGuardedCappedMixedSeries
@[expose] public section

/-! The actual six-sweep high-excess diagnostic on one named pivot,
as a function of the true accepted prefix and its original two
priority arrays. This directly applies the capped annealed estimate
without an abstract event-cover hypothesis. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.OffPathEnvelope JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.PrefixExpectation
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity MeasureTheory
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

structure ActualSixOverflowHost (Root : Type*) (g : Graph) (os : List Offer)
    (B D n sparsity : ℕ) (seed : Finset Edge) (seen : Finset ℕ) (d eta : ℝ) where
  init : ∀ T ∈ os, Eligible g T
  d₀ : ℕ
  label : Fin d₀ ≃ OfferType os
  pivot : Fin d₀
  a : Call Root g os B
  b : Call Root g os B
  c : Call Root g os B
  t₁ : ℝ
  t₂ : ℝ
  t₃ : ℝ
  aCovers : coversFocus seen (physicalCall a).focus
  bCovers : coversFocus seen (physicalCall b).focus
  cCovers : coversFocus seen (physicalCall c).focus
  aParent : (physicalCall a).parent = none
  bParent : (physicalCall b).parent = none
  cParent : (physicalCall c).parent = none
  aDepth : D+a.history.back.length ≤ B+1
  bDepth : D+b.history.back.length ≤ B+1
  cDepth : D+c.history.back.length ≤ B+1
  canonical : ∀ e ∈ g.toFinset, e.1 < e.2
  seedInside : seed ⊆ within seen g.toFinset
  enabled : ∀ T ∈ os, enabled seed T = true
  aSeed : (physicalCall a).focus ⊆ seed
  bSeed : (physicalCall b).focus ⊆ seed
  cSeed : (physicalCall c).focus ⊆ seed
  offers : Finset Offer
  offersComplete : ∀ T ∈ os, T ∈ offers
  bound : ∀ e ∈ g.toFinset, e.2 < n
  localPrice : BannedPrivateUpper g os B D d eta (2+2*((2*sparsity+15)*40))

def actualSixOverflow {Root : Type*} {g : Graph} {os : List Offer}
    {B D n sparsity : ℕ} {seed : Finset Edge} {seen : Finset ℕ} {d eta : ℝ}
    (A : ActualSixOverflowHost Root g os B D n sparsity seed seen d eta)
    (x : OfferType os × Fin 2 → ℝ) : Prop :=
  Function.Injective x ∧
    (∀ pick : Offer → Fin 2, ¬ rawOfferWalkWithin A.offers (rawReplicaPriority os x pick) D) ∧
    40 ≤ (extraSnapshot (actualPresentation Root g os B A.init) seed seen
      (mixedTrace (actualPresentation Root g os B A.init) D
        (actualSixCanonicalJobs A.init A.label A.pivot x A.a A.b A.c A.t₁ A.t₂ A.t₃))).card

set_option maxHeartbeats 2100000 in
theorem actual_six_overflow_against_accepted_prefix
    {Root : Type*}
    (T : Finset Offer) (g : Graph) (good : ℕ → Graph → Prop) (steps cap : ℕ)
    {nn m₀ δ ell : ℝ}
    (hn : 0 < nn) (hm : 0 < m₀-3*(steps:ℝ)) (hδ : 0 ≤ δ) (he : 0 ≤ ell)
    (hTracker : InducedSpreadTracker T good cap steps nn m₀ δ ell)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2)
    (hSmall : inducedSpreadLoss cap nn ((m₀-3*(steps:ℝ))/m₀) δ ell ≤ 1)
    (B D n a : ℕ) (seed : Finset Edge) (seen : Finset ℕ)
    (hThree : seed.card = 3) (hInitial : seen.card ≤ 2*seed.card)
    (hSparse : ∀ U, (within U seed).card ≤ a*U.card)
    (os : PrefixTrace steps → List Offer)
    {d eta : ℝ} (hd : 0 < d) (hEta : 0 ≤ eta)
    (cfg : ∀ h, Option (ActualSixOverflowHost Root (host g h) (os h) B D n a seed seen d eta))
    (hCap : seed.card+40+2*(2*((2*a+15)*40)*(6*D)+1) ≤ cap) :
    let clock (h : PrefixTrace steps) : Measure (OfferType (os h) × Fin 2 → ℝ) :=
      PriorityClockLaw.clockMeasure clockMeasure
    let A (h : PrefixTrace steps) : Set (OfferType (os h) × Fin 2 → ℝ) :=
      {x | traceGood good 0 g h ∧ ∃ S, cfg h = some S ∧ actualSixOverflow S x}
    let p := paddedPrefixDensity cap steps nn m₀ δ ell
    let C := (2*a+15)*40
    let α := ((2*C*6 : ℕ):ℝ)*((1+eta)^2*timeBudget d)
    let β := (1+2*d)^(4*C)
    let E := 2*40+C+1
    let R : ℝ := (seed.card+40+1 : ℕ)
    let N : ℝ := (27^3*n*6 : ℕ)
    let A₀ : ℝ := ((40+1)*n*27^C*(seed.card+40+1)^C*2^E : ℕ)
    mixedClockMass (prefixLaw T steps g) clock A ≤
      (β*p^(seed.card+40+2)*A₀)*(R^E*(E.factorial : ℝ)*Real.exp 1*Real.exp (Real.exp 1*(N*p^2*α))) := by
  intro clock A p C α β E R N A₀
  have hα : 0 ≤ α := by
    dsimp [α]
    unfold timeBudget
    exact mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (sq_nonneg _) (div_nonneg (Real.log_nonneg (by linarith)) (by positivity)))
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  let replica (h : PrefixTrace steps) : Fin 6 → Offer → Fin 2 :=
    match cfg h with
    | none => fun _ _ => 0
    | some S => sixBracePick S.label S.pivot
  have h := guarded_padded_prefix_capped_mixed_clock_series T g good steps cap hn hm hδ he
    hTracker hCanon hSmall seed seen B D n 40 C 6 2 (2*C*(6*D)+1) hCap os 0
    replica A hα hβ
  apply h
  intro h _ x hx
  obtain ⟨hg,S,hCfg,hX,hRaw,hCross⟩ := hx
  refine ⟨decide_eq_true hg,?_⟩
  have hr : replica h = sixBracePick S.label S.pivot := by simp [replica,hCfg]
  rw [hr]
  exact actual_six_brace_high_excess_decoded_witness S.init S.label S.pivot x hX S.a S.b S.c
    S.t₁ S.t₂ S.t₃ D seen S.aCovers S.bCovers S.cCovers S.aParent S.bParent S.cParent
    S.aDepth S.bDepth S.cDepth S.canonical seed S.seedInside hThree S.enabled S.aSeed
    S.bSeed S.cSeed S.offers S.offersComplete hRaw n a hSparse hInitial S.bound hd hEta S.localPrice hCross

end
end JSP960.TrueFourCycle
