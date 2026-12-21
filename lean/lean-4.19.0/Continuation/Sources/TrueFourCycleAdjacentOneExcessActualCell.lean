module

-- Unverified adjacent-OFF threshold-one specialization of the actual capped series.
public import TrueFourCycleAdjacentOneExcessCellWitness
public import TrueFourCycleAdjacentOneExcessAnnealed
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.OffPathEnvelope JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.PrefixExpectation
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory
open scoped Classical
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

theorem adjacent_paid_actual_fixed_cell
    (T : Finset Offer) (g : Graph) (good : ℕ→Graph→Prop) (steps width : ℕ)
    {nn m₀ δ ell : ℝ}
    (hn : 0<nn) (hm : 0<m₀-3*(steps:ℝ)) (hδ : 0≤δ) (he : 0≤ell)
    (hTracker : InducedSpreadTracker T good width steps nn m₀ δ ell)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hSmall : inducedSpreadLoss width nn ((m₀-3*(steps:ℝ))/m₀) δ ell≤1)
    (seed : Finset Edge) (seen : Finset ℕ) (B D n a s : ℕ)
    (hSparse : ∀ U,(within U seed).card≤a*U.card)
    (hInit : seen.card≤2*seed.card) (hSeedPos : 0<seed.card)
    (fallback : Fin (s+s))
    (hWidth : seed.card+1+2*(2*((2*a+15)*1)*((s+s)*D)+1)≤width)
    {d eta : ℝ} (hd : 0<d) (hEta : 0≤eta)
    (os : PrefixTrace steps→List Offer)
    (eligible : ∀ h U,U∈os h→Eligible (host g h) U)
    (root : ∀ h,Fin s→Call Unit (host g h) (os h) B)
    (A : ∀ h,Set (OfferType (os h) × Fin (s+1)→ℝ))
    (hActual : ∀ h, h∈(prefixLaw T steps g).outcomes → ∀ x∈A h,
      traceGood good 0 g h ∧
      seed=within seen (host g h).toFinset ∧
      (∀ U∈os h,enabled seed U=true) ∧
      (∀ i,(physicalCall (root h i)).parent=none) ∧
      (∀ i,D+(root h i).history.back.length≤B+1) ∧
      (∀ i,(physicalCall (root h i)).focus⊆seed) ∧
      (∀ i,coversFocus seen (physicalCall (root h i)).focus) ∧
      (∀ e∈(host g h).toFinset,e.1<e.2) ∧
      (∀ e∈(host g h).toFinset,e.2<n) ∧
      BannedPrivateUpper (host g h) (os h) B D d eta (2+2*((2*a+15)*1)) ∧
      Function.Injective x ∧
      (∀ pick : Offer→Fin (s+1),
        ¬rawOfferWalkWithin (os h).toFinset (rawReplicaPriority (os h) x pick) D) ∧
      1≤(extraSnapshot (actualPresentation Unit (host g h) (os h) B (eligible h))
        seed seen (mixedTrace (actualPresentation Unit (host g h) (os h) B (eligible h))
          D (higherOffPhysicalJobs (root h) x))).card) :
    let C := (2*a+15)*1
    let J := s+s
    let p := paddedPrefixDensity width steps nn m₀ δ ell
    let α := ((2*C*J:ℕ):ℝ)*((1+eta)^2*timeBudget d)
    let β := (1+2*d)^(4*C)
    let E := C+3
    let R : ℝ := (seed.card+1+1:ℕ)
    let N : ℝ := (27^3*n*J:ℕ)
    let A₀ : ℝ := (2*n*27^C*(seed.card+1+1)^C*2^E:ℕ)
    mixedClockMass (prefixLaw T steps g)
      (fun h => (PriorityClockLaw.clockMeasure clockMeasure :
        Measure (OfferType (os h)×Fin (s+1)→ℝ))) A ≤
      (β*p^(seed.card+1+2)*A₀)*(R^E*(E.factorial:ℝ)*Real.exp 1*
        Real.exp (Real.exp 1*(N*p^2*α))) := by
  intro C J p α β E R N A₀
  have hA : 0≤α := by
    dsimp [α,timeBudget]
    have hLog : 0≤Real.log (1+2*d) := Real.log_nonneg (by linarith)
    positivity
  have hB : 0≤β := by dsimp [β]; positivity
  apply adjacent_annealed_single_excess_cell T g good steps width hn hm hδ he
    hTracker hCanon hSmall seed seen B D n C J (s+1) (2*C*(J*D)+1) hWidth os
    fallback (fun _ i _=>higherOffReplicaIndex s i) A hA hB
  intro h hh x hx
  obtain ⟨hg,hSeed,hEnabled,hParent,hDepth,hFocus,hCovers,hC,hBound,hPrice,hX,hCap,hFull⟩ :=
    hActual h hh x hx
  exact ⟨decide_eq_true hg,
    adjacent_literal_cell_has_one_witness (eligible h) D (root h) fallback x hX hCap
      seed seen hSeed hSeedPos hEnabled hParent hDepth hFocus hCovers
      hC hBound a hSparse hInit hd hEta hPrice hFull⟩

#print axioms adjacent_paid_actual_fixed_cell
end
end JSP960.TrueFourCycle
