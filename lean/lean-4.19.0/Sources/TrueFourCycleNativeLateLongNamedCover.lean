module

public import TrueFourCycleNativeLateLongNamedUniform
public import TrueFourCycleNativeLateLongExteriorMarkerCover
@[expose] public section

/-! The actual low-raw named loss is covered by one chart.
The cone face, not any ordinary logical mark, indexes its loss. -/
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

def longNamedRejectedEvent
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (phys : OfferType os≃Fin m) (localOrd : EffectiveScopedBase g os B ban≃Fin d)
    (q : ℕ) (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (y : OfferType os) : Set (ScopeKeys g os B ban Bool→ℝ) :=
  let u : EffectiveScopedBase g os B ban := .inl y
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

set_option maxHeartbeats 16000000 in
theorem long_named_actual_marker_chart_covers
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i) (hL : 2≤L)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer) (κ : ℝ)
    (y : LongAnchoredPrefixHost Root g os B q n D L v vs seed seen ban κ)
    (hSeed : 0<seed.card) (hSparse : ∀ V,(within V seed).card≤2*V.card)
    (hInitial : seen.card≤2*seed.card)
    (phys : OfferType os≃Fin m) (localOrd : EffectiveScopedBase g os B ban≃Fin d)
    (hCap : q+q≤B) (hq : 0<q)
    (j₀ : Fin L) (p : Address Unit g (trimOffers os ban) B)
    (x : ScopeKeys g os B ban Bool→ℝ)
    (hx : x∈longNamedRejectedEvent y.init seed seen ban phys localOrd q y.r y.t (y.tau j₀)) :
    ∃ (b : ℕ) (code : CappedShapeCode n seed.card b 0 1 19)
      (j : LongNamedPlans L),
      b≤19*(q+1) ∧
      (∃ F M X,decodeCappedShape seed seen code=some (F,M,X) ∧
        X.card=seed.card+1+2*(b+1) ∧ X⊆g.toFinset) ∧
      x∈longNamedCataloguedEvent y.init v vs hv y.tau y.tauVerts seed seen ban q κ phys localOrd
        y.r y.t code j j₀ y.e₂ p := by
  classical
  rw [y.literalRoots] at hx ⊢
  obtain ⟨hX,hUnit,⟨mark,hReject⟩,hRaw,hRouted,hNon⟩ := hx
  have hPrice (assayBan : Finset Offer) (h : ∀ f,(incidence (os.toFinset\(trimOffers os assayBan).toFinset) f).card≤44) :=
    y.oldPrice assayBan (fun e=>h e.val)
  let u : EffectiveScopedBase g os B ban := .inl (y.tau j₀)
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
  obtain ⟨b,code,j,F,M,X,hm,hJs,hB,hD,hSize,hSub,hWithin,hSubCore,hTrim,hPaid,hCell⟩ :=
    actual_rejected_long_named_pivot_has_paid_chart y.init v vs hv hL y.tau y.tauVerts
      seed seen ban os.toFinset y.canonical y.bound y.induced y.namesExhaust y.tauSeed y.hBan
      hSeed hSparse hInitial phys localOrd j₀ p q hCap hq κ hPrice y.e₀ y.e₁ y.e₂
      y.h0 y.h1 y.h2 y.port y.labels y.t x hX hUnit mark hReject hRaw' hRouted hNon
  refine ⟨b,code,j,hB,⟨F,M,X,hD,hSize,hSub⟩,?_⟩
  change x∈longNamedCataloguedEvent y.init v vs hv y.tau y.tauVerts seed seen ban q κ phys localOrd
    r y.t code j j₀ y.e₂ p
  rw [long_named_catalogued_event_admits_fixed_cell y.init v vs hv y.tau y.tauVerts
    seed seen ban q κ phys localOrd r y.t code j j₀ y.e₂ p F M X hD hm
    ⟨hWithin,hSubCore,hTrim,hPaid⟩]
  exact hCell

end
end JSP960.TrueFourCycle

