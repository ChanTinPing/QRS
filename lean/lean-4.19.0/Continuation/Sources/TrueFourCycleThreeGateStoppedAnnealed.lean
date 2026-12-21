module

public import TrueFourCycleGuardedCappedMixedSeries
public import TrueFourCycleThreeGateStoppedWitness
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.OffPathEnvelope JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.PrefixExpectation JSP960.BookSingleSurvival.AnnealFixed
open JSP960.CodegreeMomentAssembly
open MeasureTheory
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

set_option maxHeartbeats 1700000 in
/-- A fixed rim case keeps its seed and time s across the true accepted prefix
law. The conditional trimmed roster and the three live root labels can vary
with the realized prefix. The rare raw order failure is accounted separately. -/
theorem three_gate_stopped_annealed
    (T : Finset Offer) (g : Graph) (good : ℕ→Graph→Prop)
    (steps cap : ℕ) {nn m₀ δ ell : ℝ}
    (hn : 0<nn) (hm : 0<m₀-3*(steps:ℝ)) (hδ : 0≤δ) (he : 0≤ell)
    (hTracker : InducedSpreadTracker T good cap steps nn m₀ δ ell)
    (hCanon : ∀ z∈g.toFinset,z.1<z.2)
    (hSmall : inducedSpreadLoss cap nn ((m₀-3*(steps:ℝ))/m₀) δ ell≤1)
    (seed : Finset Edge) (seen : Finset ℕ) (B D n : ℕ)
    (hCap : seed.card+1+2*(38*(3*D)+1)≤cap) (hDB : D≤B+1)
    (os : PrefixTrace steps→List Offer)
    (A : (h:PrefixTrace steps)→Set (OfferType (os h) × Fin 1→ℝ))
    (s : ℝ) {H eta : ℝ} (hH : 0<H) (hEta : 0≤eta)
    (hSeedPos : 0<seed.card) (hS : ∀ U,(within U seed).card≤2*U.card)
    (hInitial : seen.card≤2*seed.card)
    (hPhysical : ∀ h∈(prefixLaw T steps g).outcomes,∀ x∈A h,
      traceGood good 0 g h ∧
      Function.Injective x ∧
      (¬rawOfferWalkWithin (os h).toFinset (rawReplicaPriority (os h) x (fun _=>0)) D) ∧
      ∃ (hinit : ∀ t∈os h,Eligible (host g h) t) (e f d : HostEdge (host g h)),
        (∀ t∈os h,enabled seed t=true) ∧
        (∀ z∈[e,f,d],z.val∈seed) ∧
        (∀ z∈[e,f,d],coversFocus seen ({z.val}:Finset Edge)) ∧
        (∀ z∈(host g h).toFinset,z.1<z.2) ∧
        (∀ z∈(host g h).toFinset,z.2<n) ∧
        within seen (host g h).toFinset=seed ∧
        BannedPrivateUpper (host g h) (os h) B D H eta 40 ∧
        1≤(extraSnapshot (actualPresentation (Fin 3) (host g h) (os h) B hinit) seed seen
          (mixedTrace (actualPresentation (Fin 3) (host g h) (os h) B hinit) D
            (threePhysicalGateJobs (L:=B) (fun t =>x (t,0)) e f d s))).card) :
    let p := paddedPrefixDensity cap steps nn m₀ δ ell
    let α := (114:ℝ)*((1+eta)^2*timeBudget H)
    let β := (1+2*H)^76
    let R : ℝ := ((seed.card+2:ℕ):ℝ)
    let A₀ : ℝ := ((2*n*27^19*(seed.card+2)^19*2^22:ℕ):ℝ)
    mixedClockMass (prefixLaw T steps g) (fun h =>
      (PriorityClockLaw.clockMeasure clockMeasure : Measure (OfferType (os h) × Fin 1→ℝ))) A ≤
      (β*p^(seed.card+3)*A₀)*
      (R^22*((22:ℕ).factorial:ℝ)*Real.exp 1*
        Real.exp (Real.exp 1*(((27^3*n*3:ℕ):ℝ)*p^2*α))) := by
  classical
  intro p α β R A₀
  have hα : 0≤α := by
    dsimp [α,timeBudget]
    exact mul_nonneg (by norm_num)
      (mul_nonneg (sq_nonneg _) (div_nonneg (Real.log_nonneg (by linarith)) (by positivity)))
  have hβ : 0≤β := by dsimp [β]; positivity
  have hh := guarded_padded_prefix_capped_mixed_clock_series T g good steps cap hn hm hδ he
    hTracker hCanon hSmall seed seen B D n 1 19 3 1 (38*(3*D)+1) hCap os 0
    (fun _ _ _=>0) A hα hβ
  apply hh
  intro h hh x hx
  obtain ⟨hg,hInj,hWalk,hinit,e,f,d,hE,hR,hCov,hC,hB,hStart,hPrice,hCross⟩ := hPhysical h hh x hx
  refine ⟨decide_eq_true hg,?_⟩
  exact three_gate_stopped_capped_code hinit hDB e f d s x hInj seed seen hE hR hCov
    hC hB hStart hSeedPos hS hInitial hWalk hH hEta hPrice hCross

#print axioms three_gate_stopped_annealed
end
end JSP960.TrueFourCycle
