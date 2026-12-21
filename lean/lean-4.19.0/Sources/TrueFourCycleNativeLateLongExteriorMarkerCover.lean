module

public import TrueFourCycleNativeLateLongExteriorAnnealedSheet
public import TrueFourCycleNativeLateTetraExteriorMarkerCover
@[expose] public section

/-! The enclosing prefix configuration carries genuine anchored
ports (left, right, and passive closure), not three arbitrary
roots. Each literal rejected marker is then in one catalogue cell. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity AnnotatedProgram MeasureTheory Set
open scoped List ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {n B L q D m d : ℕ}
local instance (ban : Finset Offer) : DecidableEq (ScopeKeys g os B ban Bool) := Classical.decEq _

structure LongAnchoredPrefixHost (Root : Type*) (g : Graph) (os : List Offer)
    (B q n D L : ℕ) (v : ℕ) (vs : Fin (L+1)↪ℕ) (seed : Finset Edge) (seen : Finset ℕ)
    (ban : Finset Offer) (κ : ℝ) extends LongOrdinaryPrefixHost Root g os B q n D L v vs seed seen ban κ where
  namesExhaust : ∀ T∈os,faceEdges T⊆seed → ∃ j,(tau j).val=T
  e₀ : HostEdge g
  e₁ : HostEdge g
  e₂ : HostEdge g
  h0 : e₀.val=coneSpoke v vs 0
  h1 : e₁.val=coneSpoke v vs (Fin.last L)
  h2 : e₂.val=conePathClosure vs
  port : ∀ j : Fin 3,coneInitialPort v vs (canonicalSixConeMode j)∈seed
  labels : Fin 3→Root
  literalRoots : r=fun j=>rootCall (labels j) (if j=0 then {e₀} else if j=1 then {e₁} else {e₂})

theorem long_exterior_decoded_deck_recovers_support
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    {b C : ℕ} (code : CappedShapeCode n seed.card b 0 1 C) (j : longExteriorAlphabet seed)
    (D : TetraExteriorChartData g os ban) (hD : longExteriorCardDeck seed seen ban code j=some D) :
    decodeCappedShape seed seen code=some (D.plane,D.marks,D.support) := by
  unfold longExteriorCardDeck at hD
  cases hd : decodeCappedShape seed seen code with
  | none => simp [hd] at hD
  | some o =>
    obtain ⟨F,M,X⟩ := o
    rw [hd] at hD
    change (longFixedExteriorData seed ban F M j).bind _=some D at hD
    cases hF : longFixedExteriorData (g:=g) (os:=os) seed ban F M j with
    | none => simp [hF] at hD
    | some P =>
      obtain ⟨e,z,w,l⟩ := P
      rw [hF] at hD
      change some (⟨F,M,X,e,z,w,l⟩ : TetraExteriorChartData g os ban)=some D at hD
      rw [←Option.some.inj hD]

set_option maxHeartbeats 16000000 in
theorem long_exterior_actual_marker_deck_covers
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i) (hL : 2≤L)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer) (κ : ℝ)
    (y : LongAnchoredPrefixHost Root g os B q n D L v vs seed seen ban κ)
    (hSeed : 0<seed.card) (hSparse : ∀ V,(within V seed).card≤2*V.card)
    (hInitial : seen.card≤2*seed.card)
    (phys : OfferType os≃Fin m) (localOrd : EffectiveScopedBase g os B ban≃Fin d)
    (hCap : q+q≤B) (hq : 0<q)
    (u : EffectiveScopedBase g os B ban) (x : ScopeKeys g os B ban Bool→ℝ)
    (hx : x∈tetraExteriorRejectedMarkEvent y.init seed seen ban phys localOrd q y.r y.t u) :
    ∃ (b s : ℕ) (flag : Bool)
      (code : CappedShapeCode n seed.card b 0 1 (19+flag.toNat))
      (j : LongExteriorPlans seed L) (w : List (OfferType (trimOffers os ban))),
      b≤20*(q+1) ∧ s≤q ∧
      (∃ F M X,decodeCappedShape seed seen code=some (F,M,X) ∧
        X.card=seed.card+1+2*(b+1) ∧ X⊆g.toFinset) ∧
      w∈longExteriorSheetWords (B:=B) (g:=g) seed seen ban code j.1 s D ∧
      longExteriorDeckMarker seed seen ban code j.1 w=some u ∧
      x∈longExteriorCataloguedEvent y.init v vs hv y.tau y.tauVerts seed seen ban q κ phys localOrd
        y.r y.t code j w s := by
  classical
  rcases u with a|⟨e,p⟩
  · exact (Set.not_mem_empty _ hx).elim
  rw [y.literalRoots] at hx ⊢
  obtain ⟨hX,hUnit,⟨mark,hReject⟩,hRaw,hRouted,hNon⟩ := hx
  have hPrice (assayBan : Finset Offer) (h : ∀ f,(incidence (os.toFinset\(trimOffers os assayBan).toFinset) f).card≤44) :=
    y.oldPrice assayBan (fun e=>h e.val)
  let u : EffectiveScopedBase g os B ban := .inr (e,p)
  let r (j : Fin 3) : Call Root g os B := rootCall (y.labels j)
    (if j=0 then {y.e₀} else if j=1 then {y.e₁} else {y.e₂})
  let Js := sixGroupedPhysicalStages phys (rawMarkerOf ban u) r y.t
  let J := Js.map (fromScopedStage seed ban x)
  have hRaw' (j : Fin Js.length) : ¬RawReach (x∘scopedStageClock seed ban Js[j.val]) catalog nextCall q
      Js[j.val].root Js[j.val].horizon := by
    let j' : Fin J.length := Fin.cast (List.length_map _).symm j
    have hAt : J[j'.val]=fromScopedStage seed ban x Js[j.val] := List.getElem_map _
    have h := hRaw j'
    change ¬RawReach J[j'.val].get catalog nextCall q J[j'.val].root J[j'.val].cutoff at h
    rwa [hAt] at h
  obtain ⟨b,s,flag,code,j,F,M,X,z,wOld,w,l,hm,hJs,hB,hS,hSize,hSub,hDeck,hWord,hMark,
    hWithin,hSubCore,hTrim,hPaid,hCell⟩ :=
    actual_rejected_long_cone_ordinary_pivot_has_paid_deck_entry y.init v vs hv hL y.tau y.tauVerts
      seed seen ban os.toFinset y.canonical y.bound y.induced y.namesExhaust y.tauSeed y.hBan
      hSeed hSparse hInitial phys localOrd e p q hCap hq D κ y.width hPrice y.e₀ y.e₁ y.e₂
      y.h0 y.h1 y.h2 y.port y.labels y.t x hX hUnit mark hReject hRaw' hRouted hNon
  have hCD := long_exterior_decoded_deck_recovers_support seed seen ban code j.1 _ hDeck
  refine ⟨b,s,flag,code,j,w,hB.trans (Nat.mul_le_mul_right _ (by cases flag <;> decide)),hS,
    ⟨F,M,X,hCD,hSize,hSub⟩,hWord,hMark,?_⟩
  have h := long_exterior_catalogued_event_admits_fixed_cell y.init v vs hv y.tau y.tauVerts
    seed seen ban q κ phys localOrd r y.t code j w s _ e p hDeck hMark hm
    ⟨hWithin,hSubCore,hTrim,hPaid⟩
  change x∈longExteriorCataloguedEvent y.init v vs hv y.tau y.tauVerts seed seen ban q κ phys localOrd
    r y.t code j w s
  rw [h]
  exact hCell

end
end JSP960.TrueFourCycle

