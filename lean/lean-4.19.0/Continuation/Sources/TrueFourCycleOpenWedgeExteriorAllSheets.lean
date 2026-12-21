module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeExteriorAnnealedSheet
public import TrueFourCycleOpenWedgeExteriorMarkerCover
public import TrueFourCycleNativeLateLongExteriorMarkerCover
public import TrueFourCycleNativeLateTetraExteriorUnion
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


def openWedgeExteriorPrefixMarkerEvent
    {Root : Type*} (g : Graph) (good : ℕ→Graph→Prop) {steps B q n D L : ℕ} (v : ℕ) (vs : Fin (L+1)↪ℕ)
    (seed : Finset Edge) (seen : Finset ℕ)
    (_fake : Edge) (virtualHost : PrefixTrace steps→Graph)
    (os : PrefixTrace steps→List Offer) (ban : PrefixTrace steps→Finset Offer) (κ : ℝ)
    (cfg : ∀ h,Option (OpenWedgeAnchoredPrefixHost Root (virtualHost h) (os h) B q n D L v vs seed seen (ban h) κ))
    (h : PrefixTrace steps) (u : EffectiveScopedBase (virtualHost h) (os h) B (ban h)) :
    Set (ScopeKeys (virtualHost h) (os h) B (ban h) Bool→ℝ) :=
  if traceGood good 0 g h then
    match cfg h with
    | none => ∅
    | some y=>tetraExteriorRejectedMarkEvent y.init seed seen (ban h) (Fintype.equivFin _)
        (Fintype.equivFin _) q y.r y.t u
  else ∅

def openWedgeExteriorPrefixSheetEvent
    {Root : Type*} (g : Graph) (good : ℕ→Graph→Prop) {steps B q n D L : ℕ} (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (seed : Finset Edge) (seen : Finset ℕ)
    (fake : Edge) (virtualHost : PrefixTrace steps→Graph)
    (os : PrefixTrace steps→List Offer) (ban : PrefixTrace steps→Finset Offer) (κ : ℝ)
    (cfg : ∀ h,Option (OpenWedgeAnchoredPrefixHost Root (virtualHost h) (os h) B q n D L v vs seed seen (ban h) κ))
    (b s : ℕ) (flag : Bool)
    (h : PrefixTrace steps) (u : EffectiveScopedBase (virtualHost h) (os h) B (ban h)) :
    Set (ScopeKeys (virtualHost h) (os h) B (ban h) Bool→ℝ) :=
  {x | ∃ c : CappedShapeCode n seed.card b 0 1 (19+flag.toNat)×LongExteriorPlans seed L,
    ∃ w∈longExteriorSheetWords (B:=B) (g:=virtualHost h) seed seen (ban h) c.1 c.2.1 s D,
    longExteriorDeckMarker seed seen (ban h) c.1 c.2.1 w=some u ∧
    x∈(if decodedOpenWedgeChartPrefixGate (host g) (fun h=>decide (traceGood good 0 g h)) seed seen fake c.1 h=true then
      match cfg h with
      | none => ∅
      | some y=>longExteriorCataloguedEvent y.init v vs hv y.tau y.tauVerts seed seen (ban h) q κ
          (Fintype.equivFin _) (Fintype.equivFin _) y.r y.t c.1 c.2 w s
      else ∅)}

set_option maxRecDepth 5000 in
set_option maxHeartbeats 20000000 in
theorem open_wedge_exterior_against_actual_accepted_prefix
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
    (cfg : ∀ h,Option (OpenWedgeAnchoredPrefixHost Root (virtualHost h) (os h) B q n D L v vs seed seen (ban h) κ))
    (hSize : seed.card+1+2*(20*(q+1)+1)≤cap) :
    let Q := prefixLaw T steps g
    let I h := EffectiveScopedBase (virtualHost h) (os h) B (ban h)
    let X h := ScopeKeys (virtualHost h) (os h) B (ban h) Bool→ℝ
    let clock (h : PrefixTrace steps) : Measure (X h) := PriorityClockLaw.clockMeasure clockMeasure
    let event := openWedgeExteriorPrefixMarkerEvent g good v vs seed seen fake virtualHost os ban κ cfg
    let p := paddedPrefixDensity cap steps nn m₀ δ ell
    let α := paidWindowMass κ 1
    let P (b s : ℕ) := Real.exp 464*(464:ℝ)^(L+b+s)*(α^(L+b+s-557)/((L+b+s-557).factorial:ℝ))
    let hcost (b s C : ℕ) := ((n:ℝ)*(27^3*(n:ℝ))^b*(27^C*(2*(seed.card+(b:ℝ)+2))^(2*C+3)))*
          (p^(seed.card+1+2*(b+1)-1)*((Fintype.card (LongExteriorPlans seed L):ℝ)*((3*(D:ℝ))^s*P b s)))
    (∑ h∈Q.outcomes,Q.weight h*(∑ u : I h,(clock h (event h u)).toReal)) ≤
      2*(∑ b∈Finset.range (20*(q+1)+1),∑ s∈Finset.range (q+1),
        hcost b s 20) := by
  classical
  intro Q I X clock event p α P hcost
  let A := Fin (20*(q+1)+1)
  let S := Fin (q+1)
  let J := Bool×A×S
  let slice (j : J) := openWedgeExteriorPrefixSheetEvent g good v vs hv seed seen fake virtualHost os ban κ cfg j.2.1.val j.2.2.val j.1
  have hF : ∀ h, IsFiniteMeasure (clock h) := fun h=>by
    unfold clock PriorityClockLaw.clockMeasure
    letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
    infer_instance
  have hCover (h : PrefixTrace steps) (_ : h∈Q.outcomes) (u : I h) :
      event h u⊆⋃ j : J,slice j h u := by
    intro x hx
    change x∈openWedgeExteriorPrefixMarkerEvent g good v vs seed seen fake virtualHost os ban κ cfg h u at hx
    unfold openWedgeExteriorPrefixMarkerEvent at hx
    split at hx
    next hGood =>
      cases hd : cfg h with
      | none => simp only [hd,Set.mem_empty_iff_false] at hx
      | some y =>
        rw [hd] at hx
        obtain ⟨b,s,flag,code,j,w,hB,hS,⟨F,M,X₁,hCode,hX,hSub⟩,hWord,hMark,hEvent⟩ :=
          open_wedge_exterior_actual_marker_deck_covers v vs hv hL seed seen (ban h) κ y hSeed hSparse hInitial
            (Fintype.equivFin _) (Fintype.equivFin _) hCap hq u x hx
        let i : J := (flag,⟨b,by omega⟩,⟨s,by omega⟩)
        refine Set.mem_iUnion.mpr ⟨i,(code,j),w,hWord,hMark,?_⟩
        have hG : decodedOpenWedgeChartPrefixGate (host g) (fun h=>decide (traceGood good 0 g h))
            seed seen fake code h=true := by
          exact decoded_open_wedge_gate_of_augmented_support (host g)
            (fun h=>decide (traceGood good 0 g h)) seed seen fake code h F M X₁ hCode hX
            (decode_capped_shape_contains_seed seed seen code F M X₁ hCode hFake)
            (hVirtual h ▸ hSub)
            (by simpa only [decide_eq_true_eq] using hGood)
        change x∈(if decodedOpenWedgeChartPrefixGate (host g) (fun h=>decide (traceGood good 0 g h))
            seed seen fake code h=true then _ else _)
        rw [if_pos hG,hd]
        exact hEvent
    next _ => exact (Set.not_mem_empty _ hx).elim
  have hUse := @accepted_prefix_marked_mass_le_finite_deck_sum (PrefixTrace steps) J _
    I X (fun h=>inferInstanceAs (Fintype (EffectiveScopedBase (virtualHost h) (os h) B (ban h))))
    (fun h=>inferInstanceAs (MeasurableSpace (ScopeKeys (virtualHost h) (os h) B (ban h) Bool→ℝ)))
    Q clock hF event slice hCover
  let R (b s : ℕ) := hcost b s 20
  refine hUse.trans ((Finset.sum_le_sum (g:=fun j : J=>R j.2.1.val j.2.2.val) ?_).trans_eq ?_)
  · intro j _
    let cfg' (h : PrefixTrace steps) := (cfg h).map OpenWedgeAnchoredPrefixHost.toOpenWedgeOrdinaryPrefixHost
    have hBound := open_wedge_exterior_one_sheet_against_accepted_prefix T g good steps cap hn hm hδ he
      hTracker hCanon hSmall B q n D L v vs hv (show 0<L by omega) hCap hq seed seen fake virtualHost os ban κ hκ cfg'
      j.2.1.val j.2.2.val j.1
      (by have := j.2.1.isLt; change j.2.1.val<20*(q+1)+1 at this; omega)
    have h' : (∑ h∈Q.outcomes,Q.weight h*(∑ u : I h,(clock h (slice j h u)).toReal)) ≤
        hcost j.2.1.val j.2.2.val (19+j.1.toNat) := by
      refine le_trans ?_ hBound
      apply Finset.sum_le_sum
      intro h hh
      apply mul_le_mul_of_nonneg_left _ (Q.weight_nonneg h hh)
      apply Finset.sum_le_sum
      intro u _
      apply le_of_eq
      congr 2
      ext x
      simp only [slice,openWedgeExteriorPrefixSheetEvent,Set.mem_setOf_eq,cfg']
      cases hc : cfg h <;> simp [hc]
    refine h'.trans ?_
    have hb : 19+j.1.toNat≤20 := by cases j.1 <;> decide
    have he' : 2*(19+j.1.toNat)+3≤2*20+3 := by omega
    unfold R hcost
    let x : ℝ := 2*(seed.card+(j.2.1.val:ℝ)+2)
    have hX : 1≤x := by unfold x; linarith [Nat.cast_nonneg (α:=ℝ) seed.card,Nat.cast_nonneg (α:=ℝ) j.2.1.val]
    have hm₀ : 0<m₀ := by linarith [Nat.cast_nonneg (α:=ℝ) steps]
    have hp : 0≤p := by unfold p paddedPrefixDensity; positivity
    have hα := (paid_window_small_on_unit hκ (by norm_num : (1:ℝ)∈Icc 0 1)).1
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤27) hb)
        (pow_le_pow_right₀ hX he') (by positivity) (by positivity))
      (by positivity))
      (by unfold P; positivity)
  · rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
    rw [Fintype.sum_prod_type]
    rw [Fin.sum_univ_eq_sum_range (fun b=>∑ s : S,R b s.val)]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    exact Fin.sum_univ_eq_sum_range (R b) _

end
end JSP960.TrueFourCycle
