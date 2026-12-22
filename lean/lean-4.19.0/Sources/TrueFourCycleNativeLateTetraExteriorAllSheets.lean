module

public import TrueFourCycleNativeLateTetraExteriorAnnealedSheet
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


def tetraExteriorPrefixMarkerEvent
    {Root : Type*} (g : Graph) (good : ℕ→Graph→Prop) {steps B q n D : ℕ}
    (seed : Finset Edge) (seen : Finset ℕ)
    (os : PrefixTrace steps→List Offer) (ban : PrefixTrace steps→Finset Offer) (κ : ℝ)
    (cfg : ∀ h,Option (TetraOrdinaryPrefixHost Root (host g h) (os h) B q n D seed seen (ban h) κ))
    (h : PrefixTrace steps) (u : EffectiveScopedBase (host g h) (os h) B (ban h)) :
    Set (ScopeKeys (host g h) (os h) B (ban h) Bool→ℝ) :=
  if traceGood good 0 g h then
    match cfg h with
    | none => ∅
    | some y=>tetraExteriorRejectedMarkEvent y.init seed seen (ban h) (Fintype.equivFin _)
        (Fintype.equivFin _) q y.r y.t u
  else ∅

def tetraExteriorPrefixSheetEvent
    {Root : Type*} (g : Graph) (good : ℕ→Graph→Prop) {steps B q n D : ℕ}
    (seed : Finset Edge) (hSix : seed.card=6) (seen : Finset ℕ)
    (os : PrefixTrace steps→List Offer) (ban : PrefixTrace steps→Finset Offer) (κ : ℝ)
    (cfg : ∀ h,Option (TetraOrdinaryPrefixHost Root (host g h) (os h) B q n D seed seen (ban h) κ))
    (b s : ℕ) (flag : Bool)
    (h : PrefixTrace steps) (u : EffectiveScopedBase (host g h) (os h) B (ban h)) :
    Set (ScopeKeys (host g h) (os h) B (ban h) Bool→ℝ) :=
  {x | ∃ c : CappedShapeCode n seed.card b 0 1 (19+flag.toNat)×tetraExteriorAlphabet,
    ∃ w∈tetraExteriorSheetWords (B:=B) (g:=host g h) seed hSix seen (ban h) c.1 c.2 s D,
    tetraExteriorDeckMarker seed hSix seen (ban h) c.1 c.2 w=some u ∧
    x∈(if decodedLateChartPrefixGate (host g) (fun h=>decide (traceGood good 0 g h)) seed seen c.1 h=true then
      match cfg h with
      | none => ∅
      | some y=>tetraExteriorCataloguedEvent y.init seed hSix seen (ban h) q (Fintype.equivFin _)
          y.r y.t y.canonical y.induced c.1 c.2 w s
      else ∅)}

set_option maxRecDepth 5000 in
set_option maxHeartbeats 20000000 in
theorem tetra_exterior_against_actual_accepted_prefix
    {Root : Type*} [Fintype Root]
    (T : Finset Offer) (g : Graph) (good : ℕ → Graph → Prop)
    (steps cap : ℕ) {nn m₀ δ ell : ℝ}
    (hn : 0 < nn) (hm : 0 < m₀-3*(steps:ℝ)) (hδ : 0 ≤ δ) (he : 0 ≤ ell)
    (hTracker : InducedSpreadTracker T good cap steps nn m₀ δ ell)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2)
    (hSmall : inducedSpreadLoss cap nn ((m₀-3*(steps:ℝ))/m₀) δ ell ≤ 1)
    (B q n D : ℕ) (hCap : q+q≤B) (hq : 0<q) (seed : Finset Edge) (hSix : seed.card=6)
    (seen : Finset ℕ) (hSparse : ∀ V,(within V seed).card≤2*V.card)
    (hInitial : seen.card≤2*seed.card)
    (os : PrefixTrace steps→List Offer) (ban : PrefixTrace steps→Finset Offer)
    (κ : ℝ) (hκ : 1024≤κ)
    (cfg : ∀ h,Option (TetraOrdinaryPrefixHost Root (host g h) (os h) B q n D seed seen (ban h) κ))
    (hSize : seed.card+1+2*(20*(q+1)+1)≤cap) :
    let Q := prefixLaw T steps g
    let I h := EffectiveScopedBase (host g h) (os h) B (ban h)
    let X h := ScopeKeys (host g h) (os h) B (ban h) Bool→ℝ
    let clock (h : PrefixTrace steps) : Measure (X h) := PriorityClockLaw.clockMeasure clockMeasure
    let event := tetraExteriorPrefixMarkerEvent g good seed seen os ban κ cfg
    let p := paddedPrefixDensity cap steps nn m₀ δ ell
    let α := paidWindowMass κ 1
    let P (b s : ℕ) := (6:ℝ)^20*Real.exp 336*(336:ℝ)^(b+s)*(α^(b+s-443)/((b+s-443).factorial:ℝ))
    (∑ h∈Q.outcomes,Q.weight h*(∑ u : I h,(clock h (event h u)).toReal)) ≤
      2*(∑ b∈Finset.range (20*(q+1)+1),∑ s∈Finset.range (q+1),
        ((n:ℝ)*(27^3*(n:ℝ))^b*(27^20*(2*(8+(b:ℝ)))^43))*
          (p^(9+2*b)*((252:ℝ)*((3*(D:ℝ))^s*P b s)))) := by
  classical
  intro Q I X clock event p α P
  let A := Fin (20*(q+1)+1)
  let S := Fin (q+1)
  let J := Bool×A×S
  let slice (j : J) := tetraExteriorPrefixSheetEvent g good seed hSix seen os ban κ cfg j.2.1.val j.2.2.val j.1
  have hF : ∀ h, IsFiniteMeasure (clock h) := fun h=>by
    unfold clock PriorityClockLaw.clockMeasure
    let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
    infer_instance
  have hCover (h : PrefixTrace steps) (_ : h∈Q.outcomes) (u : I h) :
      event h u⊆⋃ j : J,slice j h u := by
    intro x hx
    change x∈tetraExteriorPrefixMarkerEvent g good seed seen os ban κ cfg h u at hx
    unfold tetraExteriorPrefixMarkerEvent at hx
    split at hx
    next hGood =>
      cases hd : cfg h with
      | none => simp only [hd,Set.mem_empty_iff_false] at hx
      | some y =>
        rw [hd] at hx
        obtain ⟨b,s,flag,code,j,w,hB,hS,⟨F,M,X₁,hCode,hX,hSub⟩,hWord,hMark,hEvent⟩ :=
          tetra_exterior_actual_marker_deck_covers y.init seed hSix seen (ban h) (os h).toFinset
            y.canonical y.bound y.induced y.hBan hSparse hInitial (Fintype.equivFin _) (Fintype.equivFin _)
            q hCap hq D y.width y.r y.t (fun j=>(y.roots j).1) (fun j=>(y.roots j).2.1)
            y.singleFocus u x hx
        let i : J := (flag,⟨b,by omega⟩,⟨s,by omega⟩)
        refine Set.mem_iUnion.mpr ⟨i,(code,j),w,hWord,hMark,?_⟩
        have hG : decodedLateChartPrefixGate (host g) (fun h=>decide (traceGood good 0 g h))
            seed seen code h=true := by
          exact decoded_late_chart_gate_true_of_actual_support (host g)
            (fun h=>decide (traceGood good 0 g h)) seed seen code h F M X₁ hCode hX hSub
            (by simpa only [decide_eq_true_eq] using hGood)
        change x∈(if decodedLateChartPrefixGate (host g) (fun h=>decide (traceGood good 0 g h))
            seed seen code h=true then _ else _)
        rw [ite_eq_left hG,hd]
        exact hEvent
    next _ => exact (Set.notMem_empty _ hx).elim
  have hUse := @accepted_prefix_marked_mass_le_finite_deck_sum (PrefixTrace steps) J _
    I X (fun h=>inferInstanceAs (Fintype (EffectiveScopedBase (host g h) (os h) B (ban h))))
    (fun h=>inferInstanceAs (MeasurableSpace (ScopeKeys (host g h) (os h) B (ban h) Bool→ℝ)))
    Q clock hF event slice hCover
  let R (b s : ℕ) := ((n:ℝ)*(27^3*(n:ℝ))^b*(27^20*(2*(8+(b:ℝ)))^43))*
    (p^(9+2*b)*((252:ℝ)*((3*(D:ℝ))^s*P b s)))
  refine hUse.trans ((Finset.sum_le_sum (g:=fun j : J=>R j.2.1.val j.2.2.val) ?_).trans_eq ?_)
  · intro j _
    exact tetra_exterior_one_sheet_against_accepted_prefix T g good steps cap hn hm hδ he
      hTracker hCanon hSmall B q n D hCap hq seed hSix seen os ban κ hκ cfg j.2.1.val j.2.2.val j.1
      (by have := j.2.1.isLt; change j.2.1.val<20*(q+1)+1 at this; omega)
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
