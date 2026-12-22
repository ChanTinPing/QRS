module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeExcessHost
public import TrueFourCycleActualSixModerateAnnealed
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.PrefixExpectation
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival.AnnealFixed
open JSP960.BookPrivateCavity MeasureTheory
open scoped BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

set_option maxHeartbeats 2200000 in
theorem actual_open_wedge_six_moderate_against_accepted_prefix
    {I Root : Type*} [Fintype I]
    (T : Finset Offer) (g : Graph) (good : ℕ → Graph → Prop) (steps cap : ℕ)
    {nn m₀ δ ell : ℝ}
    (hn : 0 < nn) (hm : 0 < m₀-3*(steps:ℝ)) (hδ : 0 ≤ δ) (he : 0 ≤ ell)
    (hTracker : InducedSpreadTracker T good cap steps nn m₀ δ ell)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2)
    (hSmall : inducedSpreadLoss cap nn ((m₀-3*(steps:ℝ))/m₀) δ ell ≤ 1)
    (hP : 0 < paddedPrefixDensity cap steps nn m₀ δ ell)
    (hP' : paddedPrefixDensity cap steps nn m₀ δ ell ≤ 1)
    (fake : Edge) (B D n a j : ℕ) (seed : Finset Edge) (seen : Finset ℕ)
    (hj : 0 < j) (hjC : j ≤ 40)
    (hInitial : seen.card ≤ 2*seed.card)
    (hSparse : ∀ U, (within U seed).card ≤ a*U.card)
    (os : PrefixTrace steps → List Offer) (target : I ↪ Offer)
    {d eta : ℝ} (hd : 0 < d) (hEta : 0 ≤ eta)
    (cfg : ∀ (_ : I) h, Option
      (ActualOpenWedgeSixHost Root (fake::host g h) (os h) B D n a seed seen d eta))
    (hCap : seed.card+j+2*(2*((2*a+15)*j)*(6*D)+1) ≤ cap) :
    let clock (h : PrefixTrace steps) : Measure (OfferType (os h) × Fin 2 → ℝ) :=
      PriorityClockLaw.clockMeasure clockMeasure
    let A (i : I) (h : PrefixTrace steps) : Set (OfferType (os h) × Fin 2 → ℝ) :=
      {x | traceGood good 0 g h ∧ ∃ S, cfg i h = some S ∧
        (S.label S.pivot).val = target i ∧ actualOpenWedgeSixModerate S j x}
    let p := paddedPrefixDensity cap steps nn m₀ δ ell
    let c := 2*a+15
    let C := c*j
    let α := ((2*C*6 : ℕ):ℝ)*((1+eta)^2*timeBudget d)
    let β := (1+2*d)^(4*C)
    let E := (2*c+2)*j+2
    let R : ℝ := (seed.card+j+1 : ℕ)
    let N : ℝ := (27^3*n*6 : ℕ)
    (∑ i, mixedClockMass (prefixLaw T steps g) clock (A i)) ≤
      (p⁻¹*β*p^(seed.card+j)*((27^c)^j*2^E : ℕ)) *
      (R^E*(E.factorial : ℝ)*Real.exp 1*Real.exp (Real.exp 1*(N*p^2*α))) := by
  intro clock A p c C α β E R N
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
  let pick (h : PrefixTrace steps) (i : I) : Offer → Fin 6 → Offer → Fin 2 :=
    match cfg i h with
    | none => fun _ _ _ => 0
    | some S => sixBracePickAtOffer S.label S.pivot
  let replica (h : PrefixTrace steps) (U : Offer) : Fin 6 → Offer → Fin 2 :=
    if hit : ∃ i : I, target i = U then pick h (Classical.choose hit) U else fun _ _ => 0
  have hpick (h : PrefixTrace steps) (i : I) : replica h (target i) = pick h i (target i) := by
    have hit : ∃ i' : I, target i' = target i := ⟨i,rfl⟩
    have hh : Classical.choose hit = i := target.injective (Classical.choose_spec hit)
    unfold replica
    rw [dite_eq_left hit,hh]
  apply decoded_absolute_marked_clock_series Q (fun h=>fake::host g h) os target good' seed seen
    B D n j c 6 2 (2*C*(6*D)+1) 0 replica A hP.le hα (inv_nonneg.mpr hP.le) hβ
    (fun X hX=>hPrice X (hX.trans hCap))
  intro i h _ x hx
  obtain ⟨hg,S,hCfg,hTarget,hx⟩ := hx
  obtain ⟨b,code,decoded,hDec,hPi,hCard,hSubset,hX,hMass⟩ :=
    actual_open_wedge_six_moderate_stamped_decode S hSparse hInitial j hj hjC hd hEta x hx
  have hPin : decoded.pivot = target i := hPi.trans hTarget
  have hRep : replica h decoded.pivot = sixBracePickAtOffer S.label S.pivot decoded.pivot := by
    rw [hPin,hpick]
    simp [pick,hCfg]
  have hEqual : stampedMixedEvent (g:=fake::host g h) (os:=os h) seed seen B D 0 (replica h) code =
      stampedMixedEvent (g:=fake::host g h) (os:=os h) seed seen B D 0
        (sixBracePickAtOffer S.label S.pivot) code := by
    unfold stampedMixedEvent
    rw [hDec]
    change {x | mixedPairCertificate _ _ _ _ _ _ (replica h decoded.pivot) x} =
      {x | mixedPairCertificate _ _ _ _ _ _ (sixBracePickAtOffer S.label S.pivot decoded.pivot) x}
    rw [hRep]
  exact ⟨decide_eq_true hg,b,code,decoded,hDec,hPin,hCard,hSubset,hEqual ▸ hX,hEqual ▸ hMass⟩

end
end JSP960.TrueFourCycle

