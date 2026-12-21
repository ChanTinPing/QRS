module

public import TrueFourCycleNativeLateTetraExteriorEvent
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
variable {Root : Type*} {g : Graph} {os : List Offer} {B n m d : ℕ}

set_option maxHeartbeats 13000000 in
theorem actual_rejected_tetra_exterior_is_in_decoded_chart_event
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban offers : Finset Offer)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hN : ∀ e∈g.toFinset,e.2<n)
    (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (hSix : seed.card=6) (hSparse : ∀ V,(within V seed).card≤2*V.card)
    (hInitial : seen.card≤2*seed.card)
    (phys : OfferType os≃Fin m) (localOrd : EffectiveScopedBase g os B ban≃Fin d)
    (e : HostEdge g) (p : Address Unit g (trimOffers os ban) B)
    (q : ℕ) (hCap : q+q≤B) (D : ℕ)
    (hRows : ∀ e',((physicalCatalog g (trimOffers os ban).toFinset
      (fun T hT=>hinit T ((mem_trim_iff os ban T).mp (List.mem_toFinset.mp hT)).1)).offers e').card≤D)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (hFocus : ∀ j,(physicalCall (r j)).focus⊆seed)
    (hStart : ∀ j,(r j).history.back=[])
    (hSup : ∀ j,supportedFocus (r j)) (x : ScopeKeys g os B ban Bool→ℝ)
    (hX : Function.Injective x) (hUnit : ∀ j,x j∈Icc (0:ℝ) 1) (hq : 0<q) :
    let u : EffectiveScopedBase g os B ban := .inr (e,p)
    let raw := rawMarkerOf (g:=g) (os:=os) (B:=B) ban
    let num := groupedClockOrdinal raw phys localOrd
    let Js := sixGroupedPhysicalStages phys (raw u) r t
    let J := Js.map (fromScopedStage seed ban x)
    let P := actualPresentation Root g os B hinit
    let good := fun xs=>extraSnapshot P seed seen xs=∅
    let V := (scopedCatalogueAnswerHistory catalog seed ban q Js).stopAtMarkerGuard (sequenceGuard good) []
    let f (j : Fin 3) := routedBraceScore ban num q (r j) (t j)
    let ch := masterScoreSelector x
    let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let next := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let key := realRoutedEffectiveKey (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    ∀ mark, (V.run x).2=.inr mark →
    (∀ j : Fin J.length,¬RawReach J[j.val].get catalog nextCall q J[j.val].root J[j.val].cutoff) →
    (∀ j s,¬RawReach (ch s∘key) cat next q (.inl (r j)) (t j)) →
    activePassiveBrace (num u) (f 0) (f 1) (f 2) (ordinalMasterTape num x)≠0 →
    ∃ (b s : ℕ) (flag : Bool)
      (code : CappedShapeCode n seed.card b 0 1 (19+flag.toNat))
      (j : tetraExteriorAlphabet) (F : LabelledPlane PhysicalShapeNode) (M X : Finset Edge)
      (z : Option Edge) (v Y : List (OfferType (trimOffers os ban))) (l : ℕ),
      let w := addressGateWord p
      let S := exteriorChartWordSet (g:=g) (os:=os) (B:=B) seed ban F.visibleBirthList.toFinset M z e s
      let U := lateDecodedSeen seen F
      let core := F.decodedScaffold seed ∅
      b≤(19+flag.toNat)*(q+1) ∧ s≤q ∧ s≤w.length-(l-1) ∧
      decodeCappedShape seed seen code=some (F,M,X) ∧ X.card=seed.card+1+2*(b+1) ∧ X⊆g.toFinset ∧
      tetraFixedExteriorData seed hSix ban F M j=some (e,z,v,l) ∧ M.card≤20 ∧
      S.card≤(3*D)^s ∧ Y∈S ∧ exteriorChartMark seed ban F.visibleBirthList.toFinset M z e Y=some u ∧
      within U g.toFinset=core ∧ seed⊆core ∧
      x∈tetraFixedExteriorEvent hinit seed seen ban q Js hCanon hAll e p F M l b := by
  classical
  intro u raw num Js J P good V f ch cat next key mark hFail hRaw hRouted hNon
  have H := actual_marked_tetra_exterior_rejection_is_covered_by_finite_chart
    hinit seed seen ban offers hCanon hN hAll hBan hSix hSparse hInitial phys localOrd e p
    q hCap D hRows r t hFocus hStart hSup x hX hq mark hFail hRaw hRouted hNon
  obtain ⟨b,s,flag,code,j,F,M,X,z,v,Y,l,hBirth,hDepth,hLen,hDecode,hSize,hSub,hData,hM,hCount,hY,hMark,
    hW,hSeed,_,_,hOld,hRead,hFresh⟩ := H
  refine ⟨b,s,flag,code,j,F,M,X,z,v,Y,l,hBirth,hDepth,hLen,hDecode,hSize,hSub,hData,hM,hCount,hY,hMark,
    hW,hSeed,hX,hUnit,?_,hOld,hRead,hFresh⟩
  intro i
  let i' : Fin J.length := ⟨i.val,by simpa only [J,List.length_map] using i.isLt⟩
  have hh := hRaw i'
  rwa [show J[i'.val]=fromScopedStage seed ban x Js[i.val] from List.getElem_map _] at hh

end
end JSP960.TrueFourCycle
