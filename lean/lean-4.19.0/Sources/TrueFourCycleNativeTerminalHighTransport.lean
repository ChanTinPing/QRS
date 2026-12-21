module

public import TrueFourCycleNativeTerminalLowPairMass
@[expose] public section

/-! Transport the four-query overflow to the very same Bool tape used
by the quadratic Efron--Stein comparison. This uses exact outer
measure under the coordinate equivalence. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.OffPathEnvelope JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.PrefixExpectation
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def nativeFin2TapeEquiv (os : List Offer) :
    (OfferType os×Bool→ℝ) ≃ᵐ (OfferType os×Fin 2→ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : OfferType os×Fin 2 => ℝ)
    ((Equiv.refl (OfferType os)).prodCongr finTwoEquiv.symm)

theorem nativeFin2TapeEquiv_apply (os : List Offer) (r : OfferType os×Bool→ℝ) :
    nativeFin2TapeEquiv os r=nativeFin2Tape r := by
  funext z
  obtain ⟨T,j⟩ := z
  have h : finTwoEquiv j=decide (j.val=1) := by fin_cases j <;> rfl
  have h' := Equiv.piCongrLeft_apply_apply (fun _ : OfferType os×Fin 2 => ℝ)
    ((Equiv.refl (OfferType os)).prodCongr finTwoEquiv.symm) r (T,finTwoEquiv j)
  change nativeFin2TapeEquiv os r (T,finTwoEquiv.symm (finTwoEquiv j)) = _ at h'
  rw [Equiv.symm_apply_apply] at h'
  simpa only [h,nativeFin2Tape] using h'

theorem nativeFin2Tape_measure_preimage (os : List Offer) (A : Set (OfferType os×Fin 2→ℝ)) :
    (PriorityClockLaw.clockMeasure clockMeasure) (nativeFin2Tape ⁻¹' A) =
      (PriorityClockLaw.clockMeasure clockMeasure) A := by
  have h : MeasurePreserving (nativeFin2TapeEquiv os)
      (PriorityClockLaw.clockMeasure clockMeasure) (PriorityClockLaw.clockMeasure clockMeasure) :=
    measurePreserving_piCongrLeft (fun _ : OfferType os×Fin 2 => clockMeasure)
      ((Equiv.refl (OfferType os)).prodCongr finTwoEquiv.symm)
  rw [←h.map_eq,(nativeFin2TapeEquiv os).measurableEmbedding.map_apply]
  congr 1
  ext r
  simp only [Set.mem_preimage,nativeFin2TapeEquiv_apply]

def nativeActualFourOverflowHost
    {g : Graph} {os : List Offer} {d B k n : ℕ}
    (hinit : ∀ T∈os,Eligible g T) (label : Fin d ≃ OfferType os) (i : Fin d)
    (e f : HostEdge g) (hGood : f.val∉forwardBadPartner os.toFinset e.val)
    (hCanon : ∀ u∈g.toFinset,u.1<u.2) (hBound : ∀ u∈g.toFinset,u.2<n)
    (hDepth : k≤B) {D eta : ℝ}
    (hLocal : BannedPrivateUpper g os B k D eta (2+2*(19*40))) :
    ActualFourOverflowHost Unit g os B k n e.val f.val (terminalSeen e f) D eta where
  init := hinit
  pivot := (label i).val
  a := nativeTerminalRoot B e
  b := nativeTerminalRoot B f
  t := 2
  aFocus := nativeTerminalRoot_focus B e
  bFocus := nativeTerminalRoot_focus B f
  aParent := rfl
  bParent := rfl
  aDepth := by change k+0≤B+1; omega
  bDepth := by change k+0≤B+1; omega
  canonical := hCanon
  seedInside := terminal_seed_is_inside e f
  goodPair := hGood
  bound := hBound
  localPrice := hLocal

theorem native_terminal_high_pair_maps_to_overflow
    {g : Graph} {os : List Offer} {d B k n : ℕ}
    (hinit : ∀ T∈os,Eligible g T) (label : Fin d ≃ OfferType os) (i : Fin d)
    (e f : HostEdge g) (hGood : f.val∉forwardBadPartner os.toFinset e.val)
    (hCanon : ∀ u∈g.toFinset,u.1<u.2) (hBound : ∀ u∈g.toFinset,u.2<n)
    (hDepth : k≤B) {D eta : ℝ}
    (hLocal : BannedPrivateUpper g os B k D eta (2+2*(19*40)))
    {r : OfferType os×Bool→ℝ}
    (hr : r∈nativeTerminalHighPairEvent hinit label i B k 38 (e,f)) :
    actualFourOverflow (nativeActualFourOverflowHost hinit label i e f hGood
      hCanon hBound hDepth hLocal) (nativeFin2Tape r) := by
  obtain ⟨⟨hI,_,hCap⟩,_,_,_,hBig⟩ := hr
  exact ⟨nativeFin2Tape_injective r hI,hCap,hBig⟩

set_option exponentiation.threshold 1000 in
set_option maxHeartbeats 2100000 in
theorem native_four_terminal_overflow_against_prefix
    (T : Finset Offer) (g : Graph) (good : ℕ→Graph→Prop) (steps cap : ℕ)
    {nn m₀ δ ell : ℝ}
    (hn : 0<nn) (hm : 0<m₀-3*(steps:ℝ)) (hδ : 0≤δ) (he : 0≤ell)
    (hTracker : InducedSpreadTracker T good cap steps nn m₀ δ ell)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hSmall : inducedSpreadLoss cap nn ((m₀-3*(steps:ℝ))/m₀) δ ell≤1)
    (B k n : ℕ) (e f : Edge) (seen : Finset ℕ) (hSeen : seen.card≤4)
    (os : PrefixTrace steps→List Offer) {D eta : ℝ} (hD : 0<D) (hEta : 0≤eta)
    (cfg : ∀ h,Option (ActualFourOverflowHost Unit (host g h) (os h) B k n e f seen D eta))
    (hCap : ({e,f} : Finset Edge).card+40+2*(2*(19*40)*(4*k)+1)≤cap)
    (A : ∀ h,Set (OfferType (os h)×Bool→ℝ))
    (hA : ∀ h, ∀ r∈A h,traceGood good 0 g h ∧ ∃ S,cfg h=some S ∧ actualFourOverflow S (nativeFin2Tape r)) :
    let seed : Finset Edge := {e,f}
    let clock (h : PrefixTrace steps) : Measure (OfferType (os h)×Bool→ℝ) :=
      PriorityClockLaw.clockMeasure clockMeasure
    let p := paddedPrefixDensity cap steps nn m₀ δ ell
    let C := 19*40
    let α := ((2*C*4 : ℕ):ℝ)*((1+eta)^2*timeBudget D)
    let β := (1+2*D)^(4*C)
    let E := 2*40+C+1
    let R : ℝ := (seed.card+40+1:ℕ)
    let N : ℝ := (27^3*n*4:ℕ)
    let A₀ : ℝ := ((40+1)*n*27^C*(seed.card+40+1)^C*2^E:ℕ)
    mixedClockMass (prefixLaw T steps g) clock A ≤
      (β*p^(seed.card+40+2)*A₀)*(R^E*(E.factorial:ℝ)*Real.exp 1*Real.exp (Real.exp 1*(N*p^2*α))) := by
  classical
  intro seed clock p C α β E R N A₀
  let clock' (h : PrefixTrace steps) : Measure (OfferType (os h)×Fin 2→ℝ) :=
    PriorityClockLaw.clockMeasure clockMeasure
  let A' (h : PrefixTrace steps) : Set (OfferType (os h)×Fin 2→ℝ) :=
    {x | traceGood good 0 g h ∧ ∃ S,cfg h=some S ∧ actualFourOverflow S x}
  have hB := actual_four_terminal_overflow_against_prefix T g good steps cap hn hm hδ he
    hTracker hCanon hSmall B k n e f seen hSeen os hD hEta cfg hCap
  apply le_trans _ hB
  unfold mixedClockMass
  apply Finset.sum_le_sum
  intro h hh
  apply mul_le_mul_of_nonneg_left _ ((prefixLaw T steps g).weight_nonneg h hh)
  have hSub : A h ⊆ nativeFin2Tape ⁻¹' A' h := fun r hr => hA h r hr
  have hMeasure := measure_mono (μ:=clock h) hSub
  change PriorityClockLaw.clockMeasure clockMeasure (A h)≤_ at hMeasure
  rw [nativeFin2Tape_measure_preimage] at hMeasure
  letI : IsProbabilityMeasure (clock' h) := by unfold clock' PriorityClockLaw.clockMeasure; infer_instance
  exact ENNReal.toReal_mono (measure_ne_top (clock' h) (A' h)) hMeasure

end
end JSP960.TrueFourCycle

