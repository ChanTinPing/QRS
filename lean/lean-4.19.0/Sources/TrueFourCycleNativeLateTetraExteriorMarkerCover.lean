module

public import TrueFourCycleNativeLateTetraExteriorCatalogued
@[expose] public section

/-! Canonical ordinary loss event and its coverage by the actual
priceable deck entries. Each entry yields exactly one marker
and therefore can pay at most once in the marker sum. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity AnnotatedProgram Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B n m d : ℕ}

def tetraExteriorRejectedMarkEvent
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (phys : OfferType os≃Fin m) (localOrd : EffectiveScopedBase g os B ban≃Fin d)
    (q : ℕ) (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (u : EffectiveScopedBase g os B ban) : Set (ScopeKeys g os B ban Bool→ℝ) :=
  match u with
  | .inl _ => ∅
  | .inr _ =>
    let raw := rawMarkerOf (g:=g) (os:=os) (B:=B) ban
    let num := groupedClockOrdinal raw phys localOrd
    let Js := sixGroupedPhysicalStages phys (raw u) r t
    let P := actualPresentation Root g os B hinit
    let good := fun xs=>extraSnapshot P seed seen xs=∅
    let V := (scopedCatalogueAnswerHistory catalog seed ban q Js).stopAtMarkerGuard (sequenceGuard good) []
    let f (j : Fin 3) := routedBraceScore ban num q (r j) (t j)
    let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let next := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let key := realRoutedEffectiveKey (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    {x | Function.Injective x ∧ (∀ j,x j∈Icc (0:ℝ) 1) ∧
      (∃ mark,(V.run x).2=.inr mark) ∧
      (let J := Js.map (fromScopedStage seed ban x)
       ∀ j : Fin J.length,¬RawReach J[j.val].get catalog nextCall q J[j.val].root J[j.val].cutoff) ∧
      (∀ j s,¬RawReach (masterScoreSelector x s∘key) cat next q (.inl (r j)) (t j)) ∧
      activePassiveBrace (num u) (f 0) (f 1) (f 2) (ordinalMasterTape num x)≠0}

set_option maxHeartbeats 10000000 in
theorem tetra_exterior_actual_marker_deck_covers
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (hSix : seed.card=6) (seen : Finset ℕ) (ban offers : Finset Offer)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hN : ∀ e∈g.toFinset,e.2<n)
    (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (hSparse : ∀ V,(within V seed).card≤2*V.card) (hInitial : seen.card≤2*seed.card)
    (phys : OfferType os≃Fin m) (localOrd : EffectiveScopedBase g os B ban≃Fin d)
    (q : ℕ) (hCap : q+q≤B) (hq : 0<q) (D : ℕ)
    (hRows : ∀ e',((physicalCatalog g (trimOffers os ban).toFinset
      (fun T hT=>hinit T ((mem_trim_iff os ban T).mp (List.mem_toFinset.mp hT)).1)).offers e').card≤D)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (hFocus : ∀ j,(physicalCall (r j)).focus⊆seed)
    (hStart : ∀ j,(r j).history.back=[])
    (hSup : ∀ j,supportedFocus (r j)) (u : EffectiveScopedBase g os B ban)
    (x : ScopeKeys g os B ban Bool→ℝ)
    (hx : x∈tetraExteriorRejectedMarkEvent hinit seed seen ban phys localOrd q r t u) :
    ∃ (b s : ℕ) (flag : Bool)
      (code : CappedShapeCode n seed.card b 0 1 (19+flag.toNat))
      (j : tetraExteriorAlphabet) (w : List (OfferType (trimOffers os ban))),
      b≤20*(q+1) ∧ s≤q ∧
      (∃ F M X,decodeCappedShape seed seen code=some (F,M,X) ∧
        X.card=seed.card+1+2*(b+1) ∧ X⊆g.toFinset) ∧
      w∈tetraExteriorSheetWords (B:=B) (g:=g) seed hSix seen ban code j s D ∧
      tetraExteriorDeckMarker seed hSix seen ban code j w=some u ∧
      x∈tetraExteriorCataloguedEvent hinit seed hSix seen ban q phys r t hCanon hAll code j w s := by
  classical
  rcases u with a|⟨e,p⟩
  · exact (Set.not_mem_empty _ hx).elim
  obtain ⟨hX,hU,⟨mark,hReject⟩,hRaw,hRouted,hNon⟩ := hx
  have h := actual_rejected_tetra_exterior_is_in_decoded_chart_event hinit seed seen ban offers
    hCanon hN hAll hBan hSix hSparse hInitial phys localOrd e p q hCap D hRows r t hFocus hStart hSup
    x hX hU hq mark hReject hRaw hRouted hNon
  obtain ⟨b,s,flag,code,j,F,M,X,z,v,w,l,hB,hS,hLen,hCD,hSize,hSub,hDD,hM,hCount,hW,hMK,
    hWithin,hSeed,hEvent⟩ := h
  obtain ⟨hDeck,hWord,hMark⟩ := tetra_exterior_deck_replays_matching_sheet seed hSix seen ban code j
    F M X e p z v w l s D hCD hDD hW hCount hMK
  refine ⟨b,s,flag,code,j,w,hB.trans ?_,hS,⟨F,M,X,hCD,hSize,hSub⟩,hWord,hMark,?_⟩
  · exact Nat.mul_le_mul_right _ (by cases flag <;> decide)
  · rw [tetra_exterior_catalogued_event_admits_fixed_cell hinit seed hSix seen ban q phys r t hCanon
      hAll code j w s _ e p hDeck hMark ⟨hM,hLen,hWithin,hSeed⟩]
    exact hEvent

end
end JSP960.TrueFourCycle
