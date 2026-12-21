module

public import TrueFourCycleNativeLateActualTetraBudget
public import TrueFourCycleNativeLateOrdinaryChart
public import TrueFourCycleNativeLatePhysicalRowsCalibration
@[expose] public section

/-! Once a physical host admits a chart, the actual rows on
that host prove its trim budget. This yields a joint original-
tape mass bound independent of the selected tape and the exact
number of paid old slots. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookSingleSurvival.CompetitionCones JSP960.BookSingleSurvival.CompetitionConditioning
open AnnotatedProgram MeasureTheory Set
open scoped List ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}
variable [Fintype Root]

set_option maxHeartbeats 15000000 in
theorem actual_tetra_exterior_chart_uniform_mass
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (hSix : seed.card=6) (seen : Finset ℕ) (ban : Finset Offer)
    (q : ℕ) (Js : List (ScopedStage Root g os B Bool))
    (hB : 0<B) (hCap : q+q≤B) (hq : 0<q) (hJs : 0<Js.length) (hLJs : Js.length≤6)
    (hRoot : ∀ J∈Js,(physicalCall J.root).focus⊆seed ∧ J.root.history.back=[] ∧ J.root.parent=none)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (core : Finset Edge) (enlarged : Finset ℕ) (hEnlarged : within enlarged g.toFinset=core)
    (hSub : seed⊆core)
    (oldBan : Finset Offer) (hOldBan : ∀ T∈os,T∈oldBan↔faceEdges T⊆core)
    (hInternal : ∀ T∈oldBan,faceEdges T⊆core)
    (e : HostEdge g) (p : Address Unit g (trimOffers os ban) B) (l : ℕ)
    (rows : Finset (ℕ×Edge)) (M : Finset Edge) (hM : M.card≤20)
    (b s : ℕ) (hLen : s≤(addressGateWord p).length-(l-1)) (κ : ℝ) (hκ : 1024≤κ)
    (hPriceAfterTrim :
      (∀ e : HostEdge g,(incidence (os.toFinset\(trimOffers os oldBan).toFinset) e.val).card≤78) →
      ∀ u v : HostEdge g,u≠v→∀ p : Offer,p∉(trimOffers os oldBan).toFinset→
      u.val∈faceEdges p→v.val∈faceEdges p→∀ s∈Icc (0:ℝ) 1,
      callMass (rootCall (os:=trimOffers os oldBan) (L:=B) () {u,v}) q s≤
        (4:ℝ≥0∞)*weightENN κ s)
    (hw : ∀ T∈(trimOffers os ban).toFinset,Eligible g T)
    (hC : let C := physicalCatalog g (trimOffers os ban).toFinset hw
      ∀ n∈({q,q+1}:Finset ℕ),∀ e p,p∈C.offers e→∀ s∈Icc (0:ℝ) 1,
        C.omit (C.depthHit n) e p s≤2*benchmark κ s)
    (hS : ∀ (e : HostEdge g) (s : ℝ),s∈Icc (0:ℝ) 1 →
      (callMass (rootCall (os:=trimOffers os ban) (L:=B) e {e}) (q+1) s).toReal≤2*benchmark κ s) :
    let O := ScopeKeys g os B ban Bool
    let w := addressGateWord p
    let K := ↑(deepPrivateSlots l w.length)
    let a := canonicalDeepPrivateAddress (B:=B) ban e l w
    let read := outsideSelectedPrivateCones (Rep:=Bool) ban (latePrivateEntrance e p l)
    let P := actualPresentation Root g os B hinit
    let guard := sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)
    let U := (scopedCatalogueAnswerHistory catalog seed ban q Js).stopAtMarkerGuard guard []
    let hs : seed⊆within seen g.toFinset := hAll.symm ▸ Finset.Subset.rfl
    let hh (T : Offer) (ht : T∈os) : faceEdges T⊆g.toFinset :=
      fun f hf=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T ht)) f (mem_faceEdges.mp hf))
    let pF (i : K) : O := (.inr (e,a i),false)
    ∀ event : Set (O→ℝ),
    (∀ x∈event,Function.Injective x ∧ (∀ j,x j∈Icc (0:ℝ) 1) ∧
      (∀ j : Fin Js.length,¬RawReach (x∘scopedStageClock seed ban Js[j.val]) catalog nextCall q
        Js[j.val].root Js[j.val].horizon) ∧
      (let old := (U.run x).1
       ∃ H : Chronology P seen old,
        let L := H.birthLog P hh hCanon hs
        retainedPhysicalBirthRows L M=rows ∧ M⊆L.ordinary ∧
        core=preplantRetainedPairs L (L.retainedBirths M) ∧
        b=(L.retainedBirths M).card ∧ L.extra=∅ ∧
        extraSnapshot P seed seen old=∅ ∧ Chronology P enlarged old ∧
        extraSnapshot P core enlarged old=∅) ∧
      (∀ i∈(U.queryProgram.run x).1,i∈read) ∧
      (∀ i : K,a i∈catalog (a i).1 ∧ supportedFocus (a i).1 ∧
        (nextCall (a i)).history.back.length+q≤B) ∧
      (∀ i : K,(callStem (nextCall (a i))).length=i.val.val+1 ∧
        callStem (nextCall (a i))<+:w ∧ w.take (l+1)<+:addressGateWord (a i) ∧
        w.take (l+1)<+:callStem (nextCall (a i)) ∧
        (e,w.take (l+1))∈latePrivateEntrance e p l ∧ addressGateWord (a i)<+:w) ∧
      (∀ i : K,privateRowPass (retainedSideCatalog {w} (attachCallTag e (nextCall (a i)))) q
        (x (pF i)) (fun u=>x (taggedAttachmentScopeEmbedding ban (u,false)))) ∧
      Function.Injective pF ∧
      (∀ i j : K,i.val.val<j.val.val→x (pF j)<x (pF i))) →
    let α := paidWindowMass κ 1
    let r := b+s-443
    ((PriorityClockLaw.clockMeasure clockMeasure) event).toReal ≤
      (6:ℝ)^20*Real.exp 336*(336:ℝ)^(b+s)*(α^r/(r.factorial:ℝ)) := by
  classical
  intro O w K a read P guard U hs hh pF event hEvent α r
  have hα : 0≤α := (paid_window_small_on_unit hκ (by norm_num : (1:ℝ)∈Icc 0 1)).1
  have hα₁ : α≤1 := (paid_window_small_on_unit hκ (by norm_num : (1:ℝ)∈Icc 0 1)).2.trans (by norm_num)
  by_cases hn : event.Nonempty
  · obtain ⟨x,hx⟩ := hn
    obtain ⟨_,_,hRaw,⟨H,hRows,hMO,hCore,hB',hExtra,hClean,_,_⟩,_,_,_,_,_,_⟩ := hEvent x hx
    have hQ : q≤B := by omega
    obtain ⟨hTrim,hBudget⟩ := literal_old_tetra_chart_deterministic_budgets hinit seed hSix seen ban q hQ
      hB Js hJs hRoot hCanon hAll hBan x hRaw rows M hM e oldBan core hOldBan b s l w.length hLen
      H hExtra hClean hRows hMO hCore hB'
    have hPrice := hPriceAfterTrim (fun e=>hTrim e.val)
    have hBound := matched_ordinary_exterior_chart_mass hinit seed seen ban q Js hB hCap hq hJs hRoot
      hCanon hAll hBan core enlarged hEnlarged hSub oldBan hOldBan hInternal e p l rows M κ hκ
      hPrice hw hC hS event (by
        intro y hy
        obtain ⟨hI,hU,hR,⟨H,hRows,hM,hCore,_,_,hCl,hEn,hE⟩,hRead,hCats,hGeom,hF,hInj,hO⟩ := hEvent y hy
        exact ⟨hI,hU,hR,⟨H,hRows,hM,hCore,hCl,hEn,hE⟩,hRead,hCats,hGeom,hF,hInj,hO⟩)
    exact tetra_ordinary_chart_price_toReal Js.length M.card _ _ b s α hα hα₁ hLJs hM
      (by simpa only [Fintype.card_coe] using hBudget) _ hBound
  · rw [Set.not_nonempty_iff_eq_empty.mp hn,measure_empty,ENNReal.toReal_zero]
    exact mul_nonneg (by positivity) (div_nonneg (pow_nonneg hα _) (Nat.cast_nonneg _))

end
end JSP960.TrueFourCycle
