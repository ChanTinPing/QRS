module

public import TrueFourCycleFourTerminalOverflow
public import TrueFourCycleGuardedCappedMixedSeries
@[expose] public section

/-! Annealed high defect for four complete terminal queries on a
fixed separated edge pair, on the same accepted prefix as the
forward low defect result. -/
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

structure ActualFourOverflowHost (Root : Type*) (g : Graph) (os : List Offer)
    (B D n : ℕ) (e f : Edge) (seen : Finset ℕ) (d eta : ℝ) where
  init : ∀ T∈os,Eligible g T
  pivot : Offer
  a : Call Root g os B
  b : Call Root g os B
  t : ℝ
  aFocus : (physicalCall a).focus={e}
  bFocus : (physicalCall b).focus={f}
  aParent : (physicalCall a).parent=none
  bParent : (physicalCall b).parent=none
  aDepth : D+a.history.back.length≤B+1
  bDepth : D+b.history.back.length≤B+1
  canonical : ∀ u∈g.toFinset,u.1<u.2
  seedInside : ({e,f} : Finset Edge)⊆within seen g.toFinset
  goodPair : f∉forwardBadPartner os.toFinset e
  bound : ∀ u∈g.toFinset,u.2<n
  localPrice : BannedPrivateUpper g os B D d eta (2+2*(19*40))

def actualFourOverflow {Root : Type*} {g : Graph} {os : List Offer}
    {B D n : ℕ} {e f : Edge} {seen : Finset ℕ} {d eta : ℝ}
    (cfg : ActualFourOverflowHost Root g os B D n e f seen d eta)
    (x : OfferType os×Fin 2→ℝ) : Prop :=
  Function.Injective x ∧
  (∀ pick : Offer→Fin 2,¬rawOfferWalkWithin os.toFinset (rawReplicaPriority os x pick) D) ∧
  40≤(extraSnapshot (actualPresentation Root g os B cfg.init) {e,f} seen
    (mixedTrace (actualPresentation Root g os B cfg.init) D
      (actualFourTerminalJobs cfg.pivot x cfg.a cfg.b cfg.t))).card

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2100000 in
theorem actual_four_terminal_overflow_against_prefix
    {Root : Type*} (T : Finset Offer) (g : Graph) (good : ℕ→Graph→Prop) (steps cap : ℕ)
    {nn m₀ δ ell : ℝ}
    (hn : 0<nn) (hm : 0<m₀-3*(steps:ℝ)) (hδ : 0≤δ) (he : 0≤ell)
    (hTracker : InducedSpreadTracker T good cap steps nn m₀ δ ell)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hSmall : inducedSpreadLoss cap nn ((m₀-3*(steps:ℝ))/m₀) δ ell≤1)
    (B D n : ℕ) (e f : Edge) (seen : Finset ℕ) (hSeen : seen.card≤4)
    (os : PrefixTrace steps→List Offer) {d eta : ℝ} (hd : 0<d) (hEta : 0≤eta)
    (cfg : ∀ h,Option (ActualFourOverflowHost Root (host g h) (os h) B D n e f seen d eta))
    (hCap : ({e,f} : Finset Edge).card+40+2*(2*(19*40)*(4*D)+1)≤cap) :
    let seed : Finset Edge := {e,f}
    let clock (h : PrefixTrace steps) : Measure (OfferType (os h)×Fin 2→ℝ) :=
      PriorityClockLaw.clockMeasure clockMeasure
    let A (h : PrefixTrace steps) : Set (OfferType (os h)×Fin 2→ℝ) :=
      {x | traceGood good 0 g h ∧ ∃ S,cfg h=some S ∧ actualFourOverflow S x}
    let p := paddedPrefixDensity cap steps nn m₀ δ ell
    let C := 19*40
    let α := ((2*C*4 : ℕ):ℝ)*((1+eta)^2*timeBudget d)
    let β := (1+2*d)^(4*C)
    let E := 2*40+C+1
    let R : ℝ := (seed.card+40+1:ℕ)
    let N : ℝ := (27^3*n*4:ℕ)
    let A₀ : ℝ := ((40+1)*n*27^C*(seed.card+40+1)^C*2^E:ℕ)
    mixedClockMass (prefixLaw T steps g) clock A ≤
      (β*p^(seed.card+40+2)*A₀)*(R^E*(E.factorial:ℝ)*Real.exp 1*Real.exp (Real.exp 1*(N*p^2*α))) := by
  intro seed clock A p C α β E R N A₀
  have hα : 0≤α := by
    dsimp [α,timeBudget]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _)
      (div_nonneg (Real.log_nonneg (by linarith)) (by positivity)))
  have hβ : 0≤β := by dsimp [β]; positivity
  let replica (h : PrefixTrace steps) : Fin 4→Offer→Fin 2 :=
    match cfg h with
    | none => fun _ _ => 0
    | some S => fourTerminalReplica S.pivot
  apply guarded_padded_prefix_capped_mixed_clock_series T g good steps cap hn hm hδ he
    hTracker hCanon hSmall seed seen B D n 40 C 4 2 (2*C*(4*D)+1) hCap os 0
    replica A hα hβ
  intro h _ x hx
  obtain ⟨hg,S,hCfg,hX,hRaw,hCross⟩ := hx
  refine ⟨decide_eq_true hg,?_⟩
  have hr : replica h=fourTerminalReplica S.pivot := by simp [replica,hCfg]
  rw [hr]
  exact actual_four_terminal_high_excess_decoded S.init S.pivot x hX S.a S.b S.t D
    seen e f S.goodPair S.aFocus S.bFocus S.aParent S.bParent S.aDepth S.bDepth
    S.canonical S.seedInside hSeen S.bound hRaw hd hEta S.localPrice hCross

end
end JSP960.TrueFourCycle
