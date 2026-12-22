module

public import TrueFourCycleNativeLateTetraExteriorMarkerCover
public import TrueFourCycleNativeLateTypedSuffixEnvelope
@[expose] public section

/-! One fixed pair of lengths and one of the two mark budgets
on the genuine accepted-prefix distribution. Both chart support
spread and the deck's fresh clock price pay an unconditioned
event; matching a code is not a conditioning event. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.PrefixExpectation
open AnnotatedProgram MeasureTheory Set
open scoped List ENNReal BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

structure TetraOrdinaryPrefixHost (Root : Type*) (g : Graph) (os : List Offer)
    (B q n D : ℕ) (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer) (κ : ℝ) where
  init : ∀ T∈os,Eligible g T
  r : Fin 3→Call Root g os B
  t : Fin 3→ℝ
  roots : ∀ i,(physicalCall (r i)).focus⊆seed ∧ (r i).history.back=[] ∧ (r i).parent=none
  singleFocus : ∀ i,supportedFocus (r i)
  canonical : ∀ e∈g.toFinset,e.1<e.2
  bound : ∀ e∈g.toFinset,e.2<n
  induced : within seen g.toFinset=seed
  hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed
  width : ∀ e',((physicalCatalog g (trimOffers os ban).toFinset
      (fun T hT=>init T ((mem_trim_iff os ban T).mp (List.mem_toFinset.mp hT)).1)).offers e').card≤D
  oldPrice : ∀ assayBan : Finset Offer,
    (∀ e : HostEdge g,(incidence (os.toFinset\(trimOffers os assayBan).toFinset) e.val).card≤78) →
    ∀ u v : HostEdge g,u≠v→∀ p : Offer,p∉(trimOffers os assayBan).toFinset→
    u.val∈faceEdges p→v.val∈faceEdges p→∀ s∈Icc (0:ℝ) 1,
    callMass (rootCall (os:=trimOffers os assayBan) (L:=B) () {u,v}) q s≤
      (4:ℝ≥0∞)*weightENN κ s
  omittedRate :
    let C := physicalCatalog g (trimOffers os ban).toFinset
      (fun T hT=>init T ((mem_trim_iff os ban T).mp (List.mem_toFinset.mp hT)).1)
    ∀ n∈({q,q+1}:Finset ℕ),∀ e p,p∈C.offers e→∀ s∈Icc (0:ℝ) 1,
      C.omit (C.depthHit n) e p s≤2*benchmark κ s
  singleRate : ∀ (e : HostEdge g) (s : ℝ),s∈Icc (0:ℝ) 1 →
    (callMass (rootCall (os:=trimOffers os ban) (L:=B) e {e}) (q+1) s).toReal≤2*benchmark κ s

set_option maxRecDepth 5000 in
set_option maxHeartbeats 16000000 in
theorem tetra_exterior_one_sheet_against_accepted_prefix
    {Root : Type*} [Fintype Root]
    (T : Finset Offer) (g : Graph) (good : ℕ → Graph → Prop)
    (steps cap : ℕ) {nn m₀ δ ell : ℝ}
    (hn : 0 < nn) (hm : 0 < m₀-3*(steps:ℝ)) (hδ : 0 ≤ δ) (he : 0 ≤ ell)
    (hTracker : InducedSpreadTracker T good cap steps nn m₀ δ ell)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2)
    (hSmall : inducedSpreadLoss cap nn ((m₀-3*(steps:ℝ))/m₀) δ ell ≤ 1)
    (B q n D : ℕ) (hCap : q+q≤B) (hq : 0<q) (seed : Finset Edge) (hSix : seed.card=6)
    (seen : Finset ℕ) (os : PrefixTrace steps→List Offer) (ban : PrefixTrace steps→Finset Offer)
    (κ : ℝ) (hκ : 1024≤κ)
    (cfg : ∀ h,Option (TetraOrdinaryPrefixHost Root (host g h) (os h) B q n D seed seen (ban h) κ))
    (b s : ℕ) (flag : Bool) (hSize : seed.card+1+2*(b+1)≤cap) :
    let Q := prefixLaw T steps g
    let C := 19+flag.toNat
    let Code := CappedShapeCode n seed.card b 0 1 C
    let I h := EffectiveScopedBase (host g h) (os h) B (ban h)
    let W h := List (OfferType (trimOffers (os h) (ban h)))
    let X h := ScopeKeys (host g h) (os h) B (ban h) Bool→ℝ
    let clock (h : PrefixTrace steps) : Measure (X h) := PriorityClockLaw.clockMeasure clockMeasure
    let ok (c : Code) := decodedLateChartPrefixGate (host g)
      (fun h=>decide (traceGood good 0 g h)) seed seen c
    let S (c : Code×tetraExteriorAlphabet) (h : PrefixTrace steps) : Finset (W h) :=
      tetraExteriorSheetWords (B:=B) (g:=host g h) seed hSix seen (ban h) c.1 c.2 s D
    let mark (c : Code×tetraExteriorAlphabet) (h : PrefixTrace steps) (w : W h) : Option (I h) :=
      tetraExteriorDeckMarker seed hSix seen (ban h) c.1 c.2 w
    let cell (c : Code×tetraExteriorAlphabet) (h : PrefixTrace steps) (w : W h) : Set (X h) :=
      if ok c.1 h=true then
        match cfg h with
        | none => ∅
        | some y=>tetraExteriorCataloguedEvent y.init seed hSix seen (ban h) q (Fintype.equivFin _)
            y.r y.t y.canonical y.induced c.1 c.2 w s
      else ∅
    let event (h : PrefixTrace steps) (u : I h) : Set (X h) :=
      {x | ∃ c,∃ w∈S c h,mark c h w=some u ∧ x∈cell c h w}
    let p := paddedPrefixDensity cap steps nn m₀ δ ell
    let α := paidWindowMass κ 1
    let price := (6:ℝ)^20*Real.exp 336*(336:ℝ)^(b+s)*(α^(b+s-443)/((b+s-443).factorial:ℝ))
    (∑ h∈Q.outcomes,Q.weight h*(∑ u : I h,(clock h (event h u)).toReal)) ≤
      ((n:ℝ)*(27^3*(n:ℝ))^b*(27^20*(2*(8+(b:ℝ)))^43))*
        (p^(9+2*b)*((252:ℝ)*((3*(D:ℝ))^s*price))) := by
  classical
  intro Q C Code I W X clock ok S mark cell event p α price
  have hp : 0≤p := by
    have hm₀ : 0<m₀ := by linarith [Nat.cast_nonneg (α:=ℝ) steps]
    unfold p paddedPrefixDensity
    positivity
  have hα : 0≤α := (paid_window_small_on_unit hκ (by norm_num : (1:ℝ)∈Icc 0 1)).1
  have hPrice : 0≤price := mul_nonneg (by positivity) (div_nonneg (pow_nonneg hα _) (Nat.cast_nonneg _))
  have hW : ∀ c h,(S c h).card≤(3*D)^s :=
    fun c h=>tetra_exterior_sheet_words_card (B:=B) (g:=host g h) (os:=os h) seed hSix seen
      (ban h) c.1 c.2 s D
  have hF : ∀ h, IsFiniteMeasure (clock h) := fun h=>by
    unfold clock PriorityClockLaw.clockMeasure
    let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
    infer_instance
  have hPay : ∀ c h,h∈Q.outcomes → ok c.1 h=true → ∀ w∈S c h,(clock h (cell c h w)).toReal≤price := by
    intro c h _ hOK w _
    simp only [cell,ite_eq_left hOK]
    cases hd : cfg h with
    | none => simpa only [measure_empty,ENNReal.toReal_zero] using hPrice
    | some y =>
      exact tetra_exterior_catalogued_uniform_mass y.init seed hSix seen (ban h) q (Fintype.equivFin _)
        y.r y.t hCap hq y.roots y.canonical y.induced y.hBan c.1 c.2 w s κ hκ
        y.oldPrice (fun T hT=>y.init T ((mem_trim_iff _ _ _).mp (List.mem_toFinset.mp hT)).1)
        y.omittedRate y.singleRate
  have hUse := @actual_prefix_typed_marked_suffix_envelope T g good cap steps nn m₀ δ ell
    hn hm hδ he hTracker hCanon hSmall n b C seed seen hSize tetraExteriorAlphabet _ I W X
    (fun h=>inferInstanceAs (Fintype (EffectiveScopedBase (host g h) (os h) B (ban h))))
    (fun h=>Classical.decEq (W h))
    (fun h=>inferInstanceAs (MeasurableSpace (ScopeKeys (host g h) (os h) B (ban h) Bool→ℝ)))
    clock hF event D s price hPrice
    S cell mark hW (fun h _ u x hx=>by simpa only [event,Set.mem_ofPred_eq] using hx)
    (fun c h w x hx=>by
      change ok c.1 h = true
      by_contra hh
      simp only [cell,ite_eq_right hh,Set.mem_empty_iff_false] at hx)
    hPay
  have hEq : seed.card+1+2*(b+1)=9+2*b := by omega
  rw [hEq,tetraExteriorAlphabet_card] at hUse
  push_cast at hUse
  have hFactor : 0≤p^(9+2*b)*(252*((3*(D:ℝ))^s*price)) :=
    mul_nonneg (pow_nonneg hp _) (mul_nonneg (by norm_num) (mul_nonneg (by positivity) hPrice))
  refine hUse.trans (mul_le_mul_of_nonneg_right ?_ hFactor)
  rw [hSix]
  have hCC : C≤20 := by cases flag <;> decide
  have hE : 2*C+3≤43 := by omega
  have h27 : (27:ℝ)^C≤27^20 := pow_le_pow_right₀ (by norm_num) hCC
  have hP : ((2:ℝ)*(8+(b:ℝ)))^(2*C+3)≤((2:ℝ)*(8+(b:ℝ)))^43 :=
    pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) b]) hE
  have hForm : ((6:ℝ)+(b:ℝ)+2)=8+(b:ℝ) := by ring
  simp only [Nat.cast_ofNat,hForm]
  rw [show (19683:ℝ)=27^3 by norm_num]
  exact mul_le_mul_of_nonneg_left (mul_le_mul h27 hP (by positivity) (by positivity))
    (show 0≤(n:ℝ)*(27^3*(n:ℝ))^b by positivity)

end
end JSP960.TrueFourCycle
