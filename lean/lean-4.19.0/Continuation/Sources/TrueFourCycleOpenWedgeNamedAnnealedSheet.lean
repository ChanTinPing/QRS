module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeExteriorMarkerCover
public import TrueFourCycleOpenWedgeNamedUniform
public import TrueFourCycleOpenWedgeTypedPrefixEnvelope
public import TrueFourCycleNativeLateLongNamedEffective
public import TrueFourCycleNativeLateLongExteriorAnnealedSheet
@[expose] public section

/-! One exact accepted-prefix sheet at a fixed old-birth length.
The word alphabet is Unit and the selected pivot is a named index,
so the only new factor relative to a fixed pivot is L. -/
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

set_option maxRecDepth 5000 in
set_option maxHeartbeats 16000000 in
theorem open_wedge_named_one_sheet_against_accepted_prefix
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
    (cfg : ∀ h,Option (OpenWedgeAnchoredPrefixHost Root (virtualHost h) (os h) B q n D L v vs seed seen (ban h) κ
      × Address Unit (virtualHost h) (trimOffers (os h) (ban h)) B))
    (b : ℕ) (hSize : seed.card+1+2*(b+1)≤cap) :
    let Q := prefixLaw T steps g
    let C := 19
    let Code := CappedShapeCode n seed.card b 0 1 C
    let I (_ : PrefixTrace steps) := Fin L
    let X h := ScopeKeys (virtualHost h) (os h) B (ban h) Bool→ℝ
    let clock (h : PrefixTrace steps) : Measure (X h) := PriorityClockLaw.clockMeasure clockMeasure
    let ok (c : Code) := decodedOpenWedgeChartPrefixGate (host g)
      (fun h=>decide (traceGood good 0 g h)) seed seen fake c
    let S (_ : Code×(LongNamedPlans L×Fin L)) (_ : PrefixTrace steps) : Finset Unit := {()}
    let mark (c : Code×(LongNamedPlans L×Fin L)) (_ : PrefixTrace steps) (_ : Unit) : Option (Fin L) := some c.2.2
    let cell (c : Code×(LongNamedPlans L×Fin L)) (h : PrefixTrace steps) (_ : Unit) : Set (X h) :=
      if ok c.1 h=true then
        match cfg h with
        | none => ∅
        | some (y,dummy)=>longNamedCataloguedEvent y.init v vs hv y.tau y.tauVerts seed seen (ban h) q κ
            (Fintype.equivFin _) (Fintype.equivFin _) y.r y.t c.1 c.2.1 c.2.2 y.e₂ dummy
      else ∅
    let event (h : PrefixTrace steps) (u : I h) : Set (X h) :=
      {x | ∃ c,∃ w∈S c h,mark c h w=some u ∧ x∈cell c h w}
    let p := paddedPrefixDensity cap steps nn m₀ δ ell
    let α := paidWindowMass κ 1
    let paid := L+b-557
    let price := Real.exp 464*(464:ℝ)^(L+b)*(α^paid/(paid.factorial:ℝ))
    (∑ h∈Q.outcomes,Q.weight h*(∑ u : I h,(clock h (event h u)).toReal)) ≤
      ((n:ℝ)*(27^3*(n:ℝ))^b*(27^C*(2*(seed.card+(b:ℝ)+2))^(2*C+3)))*
        (p^(seed.card+1+2*(b+1)-1)*((Fintype.card (LongNamedPlans L×Fin L):ℝ)*price)) := by
  classical
  intro Q C Code I X clock ok S mark cell event p α paid price
  let W (_ : PrefixTrace steps) := Unit
  have hp : 0≤p := by
    have hm₀ : 0<m₀ := by linarith [Nat.cast_nonneg (α:=ℝ) steps]
    unfold p paddedPrefixDensity
    positivity
  have hα : 0≤α := (paid_window_small_on_unit hκ (by norm_num : (1:ℝ)∈Icc 0 1)).1
  have hPrice : 0≤price := mul_nonneg (by positivity) (div_nonneg (pow_nonneg hα _) (Nat.cast_nonneg _))
  have hW : ∀ c h,(S c h).card≤(3*D)^0 := by simp [S]
  have hF : ∀ h, IsFiniteMeasure (clock h) := fun h=>by
    unfold clock PriorityClockLaw.clockMeasure
    let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
    infer_instance
  have hPay : ∀ c h,h∈Q.outcomes → ok c.1 h=true → ∀ w∈S c h,(clock h (cell c h w)).toReal≤price := by
    intro c h _ hOK w _
    simp only [cell,ite_eq_left hOK]
    cases hd : cfg h with
    | none => simpa only [measure_empty,ENNReal.toReal_zero] using hPrice
    | some Y =>
      obtain ⟨y,dummy⟩ := Y
      exact long_named_catalogued_uniform_mass_at_tags y.init v vs hv hL y.tau y.tauVerts seed seen (ban h)
        q κ hκ (Fintype.equivFin _) (Fintype.equivFin _) y.r y.t hCap hq y.roots y.canonical y.induced
        y.hBan y.tauSeed c.1 c.2.1 c.2.2 y.e₂ dummy
        (fun T hT=>y.init T ((mem_trim_iff _ _ _).mp (List.mem_toFinset.mp hT)).1) y.omittedRate
        (fun j dir bit t ht=>by
          dsimp only
          apply y.singleRate _ (y.tau j).val (List.mem_toFinset.mp (y.tau j).property) _ t ht
          exact coneIncomingCharge_subset_gate v vs hv dir (y.tau j).val j (y.tauVerts j)
            (canonical_cone_paid_tag_mem v vs dir j _ bit))
  have hUse := @actual_prefix_typed_marked_suffix_envelope_erase_fake T g good cap steps nn m₀ δ ell
    hn hm hδ he hTracker hCanon hSmall n b C seed seen fake (by omega) (LongNamedPlans L×Fin L) _ I W X
    (fun _=>inferInstanceAs (Fintype (Fin L)))
    (fun h=>Classical.decEq (W h))
    (fun h=>inferInstanceAs (MeasurableSpace (ScopeKeys (virtualHost h) (os h) B (ban h) Bool→ℝ)))
    clock hF event D 0 price hPrice
    S cell mark hW (fun h _ u x hx=>by simpa only [event,Set.mem_ofPred_eq] using hx)
    (fun c h w x hx=>by
      change ok c.1 h = true
      by_contra hh
      simp only [cell,ite_eq_right hh,Set.mem_empty_iff_false] at hx)
    hPay
  push_cast at hUse
  have heq : (27:ℝ)^3=19683 := by norm_num
  rw [heq]
  simpa only [pow_zero,one_mul] using hUse

end
end JSP960.TrueFourCycle
