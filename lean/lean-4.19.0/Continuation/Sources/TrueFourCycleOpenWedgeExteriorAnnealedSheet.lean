module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeExteriorUniform
public import TrueFourCycleOpenWedgeTypedPrefixEnvelope
public import TrueFourCycleNativeLateLongExteriorUniform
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

structure OpenWedgeOrdinaryPrefixHost (Root : Type*) (g : Graph) (os : List Offer)
    (B q n D L : ℕ) (v : ℕ) (vs : Fin (L+1)↪ℕ) (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer) (κ : ℝ) where
  init : ∀ T∈os,Eligible g T
  tau : Fin L→OfferType os
  tauVerts : ∀ j,faceVerts (tau j).val={v,vs j.castSucc,vs j.succ}
  tauSeed : ∀ j,faceEdges (tau j).val⊆seed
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
    (∀ e : HostEdge g,(incidence (os.toFinset\(trimOffers os assayBan).toFinset) e.val).card≤44) →
    ∀ u v : HostEdge g,u≠v→∀ p : Offer,p∈os→p∉(trimOffers os assayBan).toFinset→
    u.val∈faceEdges p→v.val∈faceEdges p→∀ s∈Icc (0:ℝ) 1,
    callMass (rootCall (os:=trimOffers os assayBan) (L:=B) () {u,v}) q s≤
      (4:ℝ≥0∞)*weightENN κ s
  omittedRate :
    let C := physicalCatalog g (trimOffers os ban).toFinset
      (fun T hT=>init T ((mem_trim_iff os ban T).mp (List.mem_toFinset.mp hT)).1)
    ∀ n∈({q,q+1}:Finset ℕ),∀ e p,p∈C.offers e→∀ s∈Icc (0:ℝ) 1,
      C.omit (C.depthHit n) e p s≤2*benchmark κ s
  singleRate : ∀ (e : HostEdge g) (T : Offer),T∈os→e.val∈faceEdges T→
    ∀ (s : ℝ),s∈Icc (0:ℝ) 1 →
    (callMass (rootCall (os:=trimOffers os ban) (L:=B) e {e}) (q+1) s).toReal≤2*benchmark κ s

set_option maxRecDepth 5000 in
set_option maxHeartbeats 16000000 in
theorem open_wedge_exterior_one_sheet_against_accepted_prefix
    {Root : Type*} [Fintype Root]
    (T : Finset Offer) (g : Graph) (good : ℕ → Graph → Prop)
    (steps cap : ℕ) {nn m₀ δ ell : ℝ}
    (hn : 0 < nn) (hm : 0 < m₀-3*(steps:ℝ)) (hδ : 0 ≤ δ) (he : 0 ≤ ell)
    (hTracker : InducedSpreadTracker T good cap steps nn m₀ δ ell)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2)
    (hSmall : inducedSpreadLoss cap nn ((m₀-3*(steps:ℝ))/m₀) δ ell ≤ 1)
    (B q n D L : ℕ) (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i) (hL : 0<L)
    (hCap : q+q≤B) (hq : 0<q) (seed : Finset Edge)
    (seen : Finset ℕ) (fake : Edge) (virtualHost : PrefixTrace steps→Graph)
    (os : PrefixTrace steps→List Offer) (ban : PrefixTrace steps→Finset Offer)
    (κ : ℝ) (hκ : 1024≤κ)
    (cfg : ∀ h,Option (OpenWedgeOrdinaryPrefixHost Root (virtualHost h) (os h) B q n D L v vs seed seen (ban h) κ))
    (b s : ℕ) (flag : Bool) (hSize : seed.card+1+2*(b+1)≤cap) :
    let Q := prefixLaw T steps g
    let C := 19+flag.toNat
    let Code := CappedShapeCode n seed.card b 0 1 C
    let I h := EffectiveScopedBase (virtualHost h) (os h) B (ban h)
    let W h := List (OfferType (trimOffers (os h) (ban h)))
    let X h := ScopeKeys (virtualHost h) (os h) B (ban h) Bool→ℝ
    let clock (h : PrefixTrace steps) : Measure (X h) := PriorityClockLaw.clockMeasure clockMeasure
    let ok (c : Code) := decodedOpenWedgeChartPrefixGate (host g)
      (fun h=>decide (traceGood good 0 g h)) seed seen fake c
    let S (c : Code×LongExteriorPlans seed L) (h : PrefixTrace steps) : Finset (W h) :=
      longExteriorSheetWords (B:=B) (g:=virtualHost h) seed seen (ban h) c.1 c.2.1 s D
    let mark (c : Code×LongExteriorPlans seed L) (h : PrefixTrace steps) (w : W h) : Option (I h) :=
      longExteriorDeckMarker seed seen (ban h) c.1 c.2.1 w
    let cell (c : Code×LongExteriorPlans seed L) (h : PrefixTrace steps) (w : W h) : Set (X h) :=
      if ok c.1 h=true then
        match cfg h with
        | none => ∅
        | some y=>longExteriorCataloguedEvent y.init v vs hv y.tau y.tauVerts seed seen (ban h) q κ
            (Fintype.equivFin _) (Fintype.equivFin _) y.r y.t c.1 c.2 w s
      else ∅
    let event (h : PrefixTrace steps) (u : I h) : Set (X h) :=
      {x | ∃ c,∃ w∈S c h,mark c h w=some u ∧ x∈cell c h w}
    let p := paddedPrefixDensity cap steps nn m₀ δ ell
    let α := paidWindowMass κ 1
    let paid := L+b+s-557
    let price := Real.exp 464*(464:ℝ)^(L+b+s)*(α^paid/(paid.factorial:ℝ))
    (∑ h∈Q.outcomes,Q.weight h*(∑ u : I h,(clock h (event h u)).toReal)) ≤
      ((n:ℝ)*(27^3*(n:ℝ))^b*(27^C*(2*(seed.card+(b:ℝ)+2))^(2*C+3)))*
        (p^(seed.card+1+2*(b+1)-1)*((Fintype.card (LongExteriorPlans seed L):ℝ)*((3*(D:ℝ))^s*price))) := by
  classical
  intro Q C Code I W X clock ok S mark cell event p α paid price
  have hp : 0≤p := by
    have hm₀ : 0<m₀ := by linarith [Nat.cast_nonneg (α:=ℝ) steps]
    unfold p paddedPrefixDensity
    positivity
  have hα : 0≤α := (paid_window_small_on_unit hκ (by norm_num : (1:ℝ)∈Icc 0 1)).1
  have hPrice : 0≤price := mul_nonneg (by positivity) (div_nonneg (pow_nonneg hα _) (Nat.cast_nonneg _))
  have hW : ∀ c h,(S c h).card≤(3*D)^s :=
    fun c h=>long_exterior_sheet_words_card (B:=B) (g:=virtualHost h) (os:=os h) seed seen
      (ban h) c.1 c.2.1 s D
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
      exact long_exterior_catalogued_uniform_mass_at_tags y.init v vs hv hL y.tau y.tauVerts seed seen (ban h)
        q κ hκ (Fintype.equivFin _) (Fintype.equivFin _) y.r y.t hCap hq y.roots y.canonical y.induced
        y.hBan y.tauSeed c.1 c.2 w s
        (fun T hT=>y.init T ((mem_trim_iff _ _ _).mp (List.mem_toFinset.mp hT)).1) y.omittedRate
        (fun j dir bit t ht=>by
          dsimp only
          apply y.singleRate _ (y.tau j).val (List.mem_toFinset.mp (y.tau j).property) _ t ht
          exact coneIncomingCharge_subset_gate v vs hv dir (y.tau j).val j (y.tauVerts j)
            (canonical_cone_paid_tag_mem v vs dir j _ bit))
  have hUse := @actual_prefix_typed_marked_suffix_envelope_erase_fake T g good cap steps nn m₀ δ ell
    hn hm hδ he hTracker hCanon hSmall n b C seed seen fake (by omega) (LongExteriorPlans seed L) _ I W X
    (fun h=>inferInstanceAs (Fintype (EffectiveScopedBase (virtualHost h) (os h) B (ban h))))
    (fun h=>Classical.decEq (W h))
    (fun h=>inferInstanceAs (MeasurableSpace (ScopeKeys (virtualHost h) (os h) B (ban h) Bool→ℝ)))
    clock hF event D s price hPrice
    S cell mark hW (fun h _ u x hx=>by simpa only [event,Set.mem_ofPred_eq] using hx)
    (fun c h w x hx=>by
      change ok c.1 h = true
      by_contra hh
      simp only [cell,ite_eq_right hh,Set.mem_empty_iff_false] at hx)
    hPay
  push_cast at hUse
  have heq : (27:ℝ)^3=19683 := by norm_num
  rw [heq]
  exact hUse

end
end JSP960.TrueFourCycle
