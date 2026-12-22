module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeNamedAnnealedSheet
public import TrueFourCycleOpenWedgeNamedCover
public import TrueFourCycleNativeLateLongNamedAnnealedSheet
public import TrueFourCycleNativeLateLongExteriorAllSheets
@[expose] public section

/-! Sum the actual rejected named losses over old scaffold sizes
and the prescribed named pivots. The prefix is still the genuine
accepted trajectory, weighted by its exact finite law. -/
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


def openWedgeNamedPrefixMarkerEvent
    {Root : Type*} (g : Graph) (good : ℕ→Graph→Prop) {steps B q n D L : ℕ} (v : ℕ) (vs : Fin (L+1)↪ℕ)
    (seed : Finset Edge) (seen : Finset ℕ)
    (_fake : Edge) (virtualHost : PrefixTrace steps→Graph)
    (os : PrefixTrace steps→List Offer) (ban : PrefixTrace steps→Finset Offer) (κ : ℝ)
    (cfg : ∀ h,Option (OpenWedgeAnchoredPrefixHost Root (virtualHost h) (os h) B q n D L v vs seed seen (ban h) κ
      × Address Unit (virtualHost h) (trimOffers (os h) (ban h)) B))
    (h : PrefixTrace steps) (u : Fin L) :
    Set (ScopeKeys (virtualHost h) (os h) B (ban h) Bool→ℝ) :=
  if traceGood good 0 g h then
    match cfg h with
    | none => ∅
    | some (y,_)=>longNamedRejectedEvent y.init seed seen (ban h) (Fintype.equivFin _)
        (Fintype.equivFin _) q y.r y.t (y.tau u)
  else ∅

def openWedgeNamedPrefixSheetEvent
    {Root : Type*} (g : Graph) (good : ℕ→Graph→Prop) {steps B q n D L : ℕ} (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (seed : Finset Edge) (seen : Finset ℕ)
    (fake : Edge) (virtualHost : PrefixTrace steps→Graph)
    (os : PrefixTrace steps→List Offer) (ban : PrefixTrace steps→Finset Offer) (κ : ℝ)
    (cfg : ∀ h,Option (OpenWedgeAnchoredPrefixHost Root (virtualHost h) (os h) B q n D L v vs seed seen (ban h) κ
      × Address Unit (virtualHost h) (trimOffers (os h) (ban h)) B))
    (b : ℕ)
    (h : PrefixTrace steps) (u : Fin L) :
    Set (ScopeKeys (virtualHost h) (os h) B (ban h) Bool→ℝ) :=
  {x | ∃ c : CappedShapeCode n seed.card b 0 1 19×(LongNamedPlans L×Fin L),
    ∃ _w∈({()}:Finset Unit),some c.2.2=some u ∧
    x∈(if decodedOpenWedgeChartPrefixGate (host g) (fun h=>decide (traceGood good 0 g h)) seed seen fake c.1 h=true then
      match cfg h with
      | none => ∅
      | some (y,dummy)=>longNamedCataloguedEvent y.init v vs hv y.tau y.tauVerts seed seen (ban h) q κ
          (Fintype.equivFin _) (Fintype.equivFin _) y.r y.t c.1 c.2.1 c.2.2 y.e₂ dummy
      else ∅)}

set_option maxRecDepth 5000 in
set_option maxHeartbeats 20000000 in
theorem open_wedge_named_against_actual_accepted_prefix
    {Root : Type*} [Fintype Root]
    (T : Finset Offer) (g : Graph) (good : ℕ → Graph → Prop)
    (steps cap : ℕ) {nn m₀ δ ell : ℝ}
    (hn : 0 < nn) (hm : 0 < m₀-3*(steps:ℝ)) (hδ : 0 ≤ δ) (he : 0 ≤ ell)
    (hTracker : InducedSpreadTracker T good cap steps nn m₀ δ ell)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2)
    (hSmall : inducedSpreadLoss cap nn ((m₀-3*(steps:ℝ))/m₀) δ ell ≤ 1)
    (B q n D L : ℕ) (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i) (hL : 2≤L)
    (hCap : q+q≤B) (hq : 0<q) (seed : Finset Edge)
    (hSeed : 0<seed.card) (seen : Finset ℕ) (hSparse : ∀ V,(within V seed).card≤2*V.card)
    (hInitial : seen.card≤2*seed.card)
    (fake : Edge) (virtualHost : PrefixTrace steps→Graph)
    (os : PrefixTrace steps→List Offer) (ban : PrefixTrace steps→Finset Offer)
    (hFake : fake∈seed)
    (hVirtual : ∀ h,(virtualHost h).toFinset=insert fake (host g h).toFinset)
    (κ : ℝ) (hκ : 1024≤κ)
    (cfg : ∀ h,Option (OpenWedgeAnchoredPrefixHost Root (virtualHost h) (os h) B q n D L v vs seed seen (ban h) κ
      × Address Unit (virtualHost h) (trimOffers (os h) (ban h)) B))
    (hSize : seed.card+1+2*(19*(q+1)+1)≤cap) :
    let Q := prefixLaw T steps g
    let I (_ : PrefixTrace steps) := Fin L
    let X h := ScopeKeys (virtualHost h) (os h) B (ban h) Bool→ℝ
    let clock (h : PrefixTrace steps) : Measure (X h) := PriorityClockLaw.clockMeasure clockMeasure
    let event := openWedgeNamedPrefixMarkerEvent g good v vs seed seen fake virtualHost os ban κ cfg
    let p := paddedPrefixDensity cap steps nn m₀ δ ell
    let α := paidWindowMass κ 1
    let P (b : ℕ) := Real.exp 464*(464:ℝ)^(L+b)*(α^(L+b-557)/((L+b-557).factorial:ℝ))
    let hcost (b : ℕ) := ((n:ℝ)*(27^3*(n:ℝ))^b*(27^19*(2*(seed.card+(b:ℝ)+2))^41))*
          (p^(seed.card+1+2*(b+1)-1)*((Fintype.card (LongNamedPlans L×Fin L):ℝ)*P b))
    (∑ h∈Q.outcomes,Q.weight h*(∑ u : I h,(clock h (event h u)).toReal)) ≤
      ∑ b∈Finset.range (19*(q+1)+1), hcost b := by
  classical
  intro Q I X clock event p α P hcost
  let J := Fin (19*(q+1)+1)
  let slice (j : J) := openWedgeNamedPrefixSheetEvent g good v vs hv seed seen fake virtualHost os ban κ cfg j.val
  have hF : ∀ h, IsFiniteMeasure (clock h) := fun h=>by
    unfold clock PriorityClockLaw.clockMeasure
    let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
    infer_instance
  have hCover (h : PrefixTrace steps) (_ : h∈Q.outcomes) (u : I h) :
      event h u⊆⋃ j : J,slice j h u := by
    intro x hx
    change x∈openWedgeNamedPrefixMarkerEvent g good v vs seed seen fake virtualHost os ban κ cfg h u at hx
    unfold openWedgeNamedPrefixMarkerEvent at hx
    split at hx
    next hGood =>
      cases hd : cfg h with
      | none => simp only [hd,Set.mem_empty_iff_false] at hx
      | some Y =>
        obtain ⟨y,dummy⟩ := Y
        rw [hd] at hx
        obtain ⟨b,code,j,hB,⟨F,M,X₁,hCode,hX,hSub⟩,hEvent⟩ :=
          open_wedge_named_actual_marker_chart_covers v vs hv hL seed seen (ban h) κ y hSeed hSparse hInitial
            (Fintype.equivFin _) (Fintype.equivFin _) hCap hq u dummy x hx
        let i : J := ⟨b,by omega⟩
        refine Set.mem_iUnion.mpr ⟨i,(code,j,u),(),by simp,rfl,?_⟩
        have hG : decodedOpenWedgeChartPrefixGate (host g) (fun h=>decide (traceGood good 0 g h))
            seed seen fake code h=true := by
          exact decoded_open_wedge_gate_of_augmented_support (host g)
            (fun h=>decide (traceGood good 0 g h)) seed seen fake code h F M X₁ hCode hX
            (decode_capped_shape_contains_seed seed seen code F M X₁ hCode hFake)
            (hVirtual h ▸ hSub)
            (by simpa only [decide_eq_true_eq] using hGood)
        change x∈(if decodedOpenWedgeChartPrefixGate (host g) (fun h=>decide (traceGood good 0 g h))
            seed seen fake code h=true then _ else _)
        rw [ite_eq_left hG,hd]
        exact hEvent
    next _ => exact (Set.notMem_empty _ hx).elim
  have hUse := @accepted_prefix_marked_mass_le_finite_deck_sum (PrefixTrace steps) J _
    I X (fun _=>inferInstanceAs (Fintype (Fin L)))
    (fun h=>inferInstanceAs (MeasurableSpace (ScopeKeys (virtualHost h) (os h) B (ban h) Bool→ℝ)))
    Q clock hF event slice hCover
  refine hUse.trans ((Finset.sum_le_sum (g:=fun j : J=>hcost j.val) ?_).trans_eq ?_)
  · intro j _
    exact open_wedge_named_one_sheet_against_accepted_prefix T g good steps cap hn hm hδ he
      hTracker hCanon hSmall B q n D L v vs hv (show 0<L by omega) hCap hq seed seen fake virtualHost os ban κ hκ cfg
      j.val (by have := j.isLt; change j.val<19*(q+1)+1 at this; omega)
  · exact Fin.sum_univ_eq_sum_range hcost _

end
end JSP960.TrueFourCycle
