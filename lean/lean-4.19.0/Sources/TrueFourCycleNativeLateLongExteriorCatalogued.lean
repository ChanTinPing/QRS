module

public import TrueFourCycleNativeLateLongRejectedDeck
public import TrueFourCycleNativeLateLongExteriorDeck
@[expose] public section

/-! The deterministic accepted-prefix dictionary: a word and
a finite plan identify at most one ordinary pivot and one paid
chart. Inadmissible geometry produces the empty event. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity AnnotatedProgram MeasureTheory Set
open scoped List ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {n B L m d b C : ℕ}
local instance (ban : Finset Offer) : DecidableEq (ScopeKeys g os B ban Bool) := Classical.decEq _

def longExteriorCataloguedEvent
    (hinit : ∀ T∈os,Eligible g T)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (q : ℕ) (κ : ℝ) (phys : OfferType os≃Fin m)
    (localOrd : EffectiveScopedBase g os B ban≃Fin d)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (code : CappedShapeCode n seed.card b 0 1 C) (j : LongExteriorPlans seed L)
    (Y : List (OfferType (trimOffers os ban))) (s : ℕ) :
    Set (ScopeKeys g os B ban Bool→ℝ) := by
  classical
  exact match longExteriorCardDeck (g:=g) (os:=os) seed seen ban code j.1,
    longExteriorDeckMarker (g:=g) (os:=os) (B:=B) seed seen ban code j.1 Y with
  | some D,some (.inr (e,p)) =>
    let core := D.plane.decodedScaffold seed ∅
    let enlarged := lateDecodedSeen seen D.plane
    let oldBan := os.toFinset.filter (fun T=>faceEdges T⊆core)
    let u : EffectiveScopedBase g os B ban := .inr (e,p)
    let raw := rawMarkerOf (g:=g) (os:=os) (B:=B) ban
    let num := groupedClockOrdinal raw phys localOrd
    let Js := sixGroupedPhysicalStages phys (raw u) r t
    let hJs : Js.length=6 := List.length_ofFn
    let mode := sixPhysicalConeMode phys (raw u) r t
    if hM : D.marks.card≤20 then
      let old := longPlanOldSet j.2.1
      let fresh := longPlanFreshSet j.2.1
      let phaseN (i : old) := Fin.cast hJs.symm ((longPlanOldPhase j.2.1 i.val).getD 0)
      let phaseP (i : D.marks) := Fin.cast hJs.symm (decodeExteriorOldPhase D.marks hM j.2.2.1 i)
      let dirF (i : fresh) := ((longPlanFreshChoice j.2.1 i.val).getD (false,false,false,false)).1
      let select := fixedExteriorFreshSelector num (num u) j.2.2.2.1 j.2.2.2.2
      let ww := fun a=>(decodedOldRosterWord (os:=os) seed ban D.plane.visibleBirthList.toFinset D.marks a).reverse
      let aa (a : D.marks) := decodedOldRosterAttachment (os:=os) seed ban D.plane.visibleBirthList.toFinset D.marks e a.val
      let S := retainedInteriorRoster D.marks ww aa
      if within enlarged g.toFinset=core ∧ seed⊆core ∧
          (∀ f,(incidence (os.toFinset\(trimOffers os oldBan).toFinset) f).card≤44) ∧
          L+b+s-557≤old.card+S.card+fresh.card+(deepPrivateSlots D.seam (addressGateWord p).length).card
      then actualLongFixedChartCell hinit v vs hv τ hτ seed seen ban q Js mode core enlarged oldBan κ
        e p D.seam D.marks D.plane.visibleBirthList.toFinset phaseP old fresh phaseN dirF select
      else ∅
    else ∅
  | _,_ => ∅

theorem long_exterior_catalogued_event_admits_fixed_cell
    (hinit : ∀ T∈os,Eligible g T)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (q : ℕ) (κ : ℝ) (phys : OfferType os≃Fin m) (localOrd : EffectiveScopedBase g os B ban≃Fin d)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (code : CappedShapeCode n seed.card b 0 1 C) (j : LongExteriorPlans seed L)
    (Y : List (OfferType (trimOffers os ban))) (s : ℕ)
    (D : TetraExteriorChartData g os ban) (e : HostEdge g) (p : Address Unit g (trimOffers os ban) B)
    (hD : longExteriorCardDeck seed seen ban code j.1=some D)
    (hM : longExteriorDeckMarker seed seen ban code j.1 Y=some (.inr (e,p)))
    (hBound : D.marks.card≤20) :
    let core := D.plane.decodedScaffold seed ∅
    let enlarged := lateDecodedSeen seen D.plane
    let oldBan := os.toFinset.filter (fun T=>faceEdges T⊆core)
    let u : EffectiveScopedBase g os B ban := .inr (e,p)
    let raw := rawMarkerOf (g:=g) (os:=os) (B:=B) ban
    let num := groupedClockOrdinal raw phys localOrd
    let Js := sixGroupedPhysicalStages phys (raw u) r t
    let hJs : Js.length=6 := List.length_ofFn
    let mode := sixPhysicalConeMode phys (raw u) r t
    let old := longPlanOldSet j.2.1
    let fresh := longPlanFreshSet j.2.1
    let phaseN (i : old) := Fin.cast hJs.symm ((longPlanOldPhase j.2.1 i.val).getD 0)
    let phaseP (i : D.marks) := Fin.cast hJs.symm (decodeExteriorOldPhase D.marks hBound j.2.2.1 i)
    let dirF (i : fresh) := ((longPlanFreshChoice j.2.1 i.val).getD (false,false,false,false)).1
    let select := fixedExteriorFreshSelector num (num u) j.2.2.2.1 j.2.2.2.2
    let ww := fun a=>(decodedOldRosterWord (os:=os) seed ban D.plane.visibleBirthList.toFinset D.marks a).reverse
    let aa (a : D.marks) := decodedOldRosterAttachment (os:=os) seed ban D.plane.visibleBirthList.toFinset D.marks e a.val
    let S := retainedInteriorRoster D.marks ww aa
    (within enlarged g.toFinset=core ∧ seed⊆core ∧
      (∀ f,(incidence (os.toFinset\(trimOffers os oldBan).toFinset) f).card≤44) ∧
      L+b+s-557≤old.card+S.card+fresh.card+(deepPrivateSlots D.seam (addressGateWord p).length).card) →
    longExteriorCataloguedEvent hinit v vs hv τ hτ seed seen ban q κ phys localOrd r t code j Y s=
      actualLongFixedChartCell hinit v vs hv τ hτ seed seen ban q Js mode core enlarged oldBan κ
        e p D.seam D.marks D.plane.visibleBirthList.toFinset phaseP old fresh phaseN dirF select := by
  classical
  intro core enlarged oldBan u raw num Js hJs mode old fresh phaseN phaseP dirF select ww aa S h
  unfold longExteriorCataloguedEvent
  rw [hD,hM]
  dsimp only
  rw [dite_eq_left hBound]
  exact ite_eq_left h

end
end JSP960.TrueFourCycle

