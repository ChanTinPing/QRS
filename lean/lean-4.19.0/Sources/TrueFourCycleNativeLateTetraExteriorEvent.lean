module

public import TrueFourCycleNativeLateTetraExteriorCovered
@[expose] public section

/-! A fixed exterior chart's event, on its original scope tape.
This is a test of the supplied tape; the chain order and old phase
plan are quantified by the fixed-chart mass theorem. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open JSP960.BookSingleSurvival.CompetitionCones JSP960.BookSingleSurvival.CompetitionConditioning
open AnnotatedProgram MeasureTheory Set
open scoped List ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

def tetraFixedExteriorEvent
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (q : ℕ) (Js : List (ScopedStage Root g os B Bool))
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (e : HostEdge g) (p : Address Unit g (trimOffers os ban) B)
    (F : LabelledPlane PhysicalShapeNode) (M : Finset Edge) (l b : ℕ) :
    Set (ScopeKeys g os B ban Bool→ℝ) :=
    let rows := F.visibleBirthList.toFinset
    let enlarged := lateDecodedSeen seen F
    let core := F.decodedScaffold seed ∅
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
    {x : O→ℝ | Function.Injective x ∧ (∀ j,x j∈Icc (0:ℝ) 1) ∧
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
      (∀ i j : K,i.val.val<j.val.val→x (pF j)<x (pF i))}
set_option maxHeartbeats 12500000 in
theorem tetra_fixed_exterior_event_uniform_mass [Fintype Root]
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (hSix : seed.card=6) (seen : Finset ℕ) (ban : Finset Offer)
    (q : ℕ) (Js : List (ScopedStage Root g os B Bool))
    (hB : 0<B) (hCap : q+q≤B) (hq : 0<q) (hJs : 0<Js.length) (hLJs : Js.length≤6)
    (hRoot : ∀ J∈Js,(physicalCall J.root).focus⊆seed ∧ J.root.history.back=[] ∧ J.root.parent=none)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (e : HostEdge g) (p : Address Unit g (trimOffers os ban) B)
    (F : LabelledPlane PhysicalShapeNode) (M : Finset Edge) (hM : M.card≤20)
    (l b s : ℕ) (hLen : s≤(addressGateWord p).length-(l-1))
    (κ : ℝ) (hκ : 1024≤κ)
    (hPriceAfterTrim : ∀ assayBan : Finset Offer,
      (∀ e : HostEdge g,(incidence (os.toFinset\(trimOffers os assayBan).toFinset) e.val).card≤78) →
      ∀ u v : HostEdge g,u≠v→∀ p : Offer,p∉(trimOffers os assayBan).toFinset→
      u.val∈faceEdges p→v.val∈faceEdges p→∀ s∈Icc (0:ℝ) 1,
      JSP960.BookSingleSurvival.PreparedCalibration.callMass
        (rootCall (os:=trimOffers os assayBan) (L:=B) () {u,v}) q s≤
        (4:ℝ≥0∞)*JSP960.BookSingleSurvival.OffPathTiming.weightENN κ s)
    (hw : ∀ T∈(trimOffers os ban).toFinset,Eligible g T)
    (hC : let C := physicalCatalog g (trimOffers os ban).toFinset hw
      ∀ n∈({q,q+1}:Finset ℕ),∀ e p,p∈C.offers e→∀ s∈Icc (0:ℝ) 1,
        C.omit (C.depthHit n) e p s≤2*benchmark κ s)
    (hS : ∀ (e : HostEdge g) (s : ℝ),s∈Icc (0:ℝ) 1 →
      (JSP960.BookSingleSurvival.PreparedCalibration.callMass
        (rootCall (os:=trimOffers os ban) (L:=B) e {e}) (q+1) s).toReal≤2*benchmark κ s)
    (hWithin : within (lateDecodedSeen seen F) g.toFinset=F.decodedScaffold seed ∅)
    (hSub : seed⊆F.decodedScaffold seed ∅) :
    let α := paidWindowMass κ 1
    let r := b+s-443
    ((PriorityClockLaw.clockMeasure clockMeasure)
      (tetraFixedExteriorEvent hinit seed seen ban q Js hCanon hAll e p F M l b)).toReal ≤
      (6:ℝ)^20*Real.exp 336*(336:ℝ)^(b+s)*(α^r/(r.factorial:ℝ)) := by
  classical
  let core := F.decodedScaffold seed ∅
  let oldBan := os.toFinset.filter (fun T=>faceEdges T⊆core)
  exact actual_tetra_exterior_chart_uniform_mass hinit seed hSix seen ban q Js hB hCap hq hJs hLJs hRoot
    hCanon hAll hBan core (lateDecodedSeen seen F) hWithin hSub oldBan
    (fun T hT=>by simp [oldBan,hT]) (fun T hT=>(Finset.mem_filter.mp hT).2) e p l
    F.visibleBirthList.toFinset M hM b s hLen κ hκ (hPriceAfterTrim oldBan) hw hC hS
    _ (fun x hx=>hx)
end
end JSP960.TrueFourCycle
