module

public import TrueFourCycleNativeLateLongNamedRejectedChart
@[expose] public section

/-! For a named pivot the physical clock key is the prescribed cone
face itself. An accepted-prefix dictionary needs only a forest code,
a constant-alphabet cone plan, and two bits for the true selectors. -/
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

abbrev LongNamedPlans (L : ℕ) := LongConeNamedPlan L×(Fin 20→Fin 6)×Bool×Bool

theorem long_named_plans_card (L : ℕ) :
    Fintype.card (LongNamedPlans L)=4*6^20*23^L := by
  simp only [LongNamedPlans,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    arbitrarily_long_cone_named_plan_count]
  ring

def longNamedCataloguedEvent
    (hinit : ∀ T∈os,Eligible g T)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (q : ℕ) (κ : ℝ) (phys : OfferType os≃Fin m)
    (localOrd : EffectiveScopedBase g os B ban≃Fin d)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (code : CappedShapeCode n seed.card b 0 1 19) (j : LongNamedPlans L)
    (y : Fin L) (e : HostEdge g) (p : Address Unit g (trimOffers os ban) B) :
    Set (ScopeKeys g os B ban Bool→ℝ) := by
  classical
  exact match decodeCappedShape seed seen code with
  | some (F,M,X) =>
    let core := F.decodedScaffold seed ∅
    let enlarged := lateDecodedSeen seen F
    let oldBan := os.toFinset.filter (fun T=>faceEdges T⊆core)
    let u : EffectiveScopedBase g os B ban := .inl (τ y)
    let raw := rawMarkerOf (g:=g) (os:=os) (B:=B) ban
    let num := groupedClockOrdinal raw phys localOrd
    let Js := sixGroupedPhysicalStages phys (raw u) r t
    let hJs : Js.length=6 := List.length_ofFn
    let mode := sixPhysicalConeMode phys (raw u) r t
    if hM : M.card≤20 then
      let old := longPlanOldSet j.1
      let fresh := longPlanFreshSet j.1
      let phaseN (i : old) := Fin.cast hJs.symm ((longPlanOldPhase j.1 i.val).getD 0)
      let phaseP (i : M) := Fin.cast hJs.symm (decodeExteriorOldPhase M hM j.2.1 i)
      let dirF (i : fresh) := ((longPlanFreshChoice j.1 i.val).getD (false,false,false,false)).1
      let select := fixedExteriorFreshSelector num (num u) j.2.2.1 j.2.2.2
      let ww := fun a=>(decodedOldRosterWord (os:=os) seed ban F.visibleBirthList.toFinset M a).reverse
      let aa (a : M) := decodedOldRosterAttachment (os:=os) seed ban F.visibleBirthList.toFinset M e a.val
      let S := retainedInteriorRoster M ww aa
      if within enlarged g.toFinset=core ∧ seed⊆core ∧
          (∀ f,(incidence (os.toFinset\(trimOffers os oldBan).toFinset) f).card≤44) ∧
          L+b-554≤old.card+S.card+fresh.card
      then actualLongFixedChartCell hinit v vs hv τ hτ seed seen ban q Js mode core enlarged oldBan κ
        e p (addressGateWord p).length M F.visibleBirthList.toFinset phaseP old fresh phaseN dirF select
      else ∅
    else ∅
  | none => ∅

theorem long_named_catalogued_event_admits_fixed_cell
    (hinit : ∀ T∈os,Eligible g T)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (q : ℕ) (κ : ℝ) (phys : OfferType os≃Fin m) (localOrd : EffectiveScopedBase g os B ban≃Fin d)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (code : CappedShapeCode n seed.card b 0 1 19) (j : LongNamedPlans L)
    (y : Fin L) (e : HostEdge g) (p : Address Unit g (trimOffers os ban) B)
    (F : LabelledPlane PhysicalShapeNode) (M X : Finset Edge)
    (hD : decodeCappedShape seed seen code=some (F,M,X))
    (hBound : M.card≤20) :
    let core := F.decodedScaffold seed ∅
    let enlarged := lateDecodedSeen seen F
    let oldBan := os.toFinset.filter (fun T=>faceEdges T⊆core)
    let u : EffectiveScopedBase g os B ban := .inl (τ y)
    let raw := rawMarkerOf (g:=g) (os:=os) (B:=B) ban
    let num := groupedClockOrdinal raw phys localOrd
    let Js := sixGroupedPhysicalStages phys (raw u) r t
    let hJs : Js.length=6 := List.length_ofFn
    let mode := sixPhysicalConeMode phys (raw u) r t
    let old := longPlanOldSet j.1
    let fresh := longPlanFreshSet j.1
    let phaseN (i : old) := Fin.cast hJs.symm ((longPlanOldPhase j.1 i.val).getD 0)
    let phaseP (i : M) := Fin.cast hJs.symm (decodeExteriorOldPhase M hBound j.2.1 i)
    let dirF (i : fresh) := ((longPlanFreshChoice j.1 i.val).getD (false,false,false,false)).1
    let select := fixedExteriorFreshSelector num (num u) j.2.2.1 j.2.2.2
    let ww := fun a=>(decodedOldRosterWord (os:=os) seed ban F.visibleBirthList.toFinset M a).reverse
    let aa (a : M) := decodedOldRosterAttachment (os:=os) seed ban F.visibleBirthList.toFinset M e a.val
    let S := retainedInteriorRoster M ww aa
    (within enlarged g.toFinset=core ∧ seed⊆core ∧
      (∀ f,(incidence (os.toFinset\(trimOffers os oldBan).toFinset) f).card≤44) ∧
      L+b-554≤old.card+S.card+fresh.card) →
    longNamedCataloguedEvent hinit v vs hv τ hτ seed seen ban q κ phys localOrd r t code j y e p=
      actualLongFixedChartCell hinit v vs hv τ hτ seed seen ban q Js mode core enlarged oldBan κ
        e p (addressGateWord p).length M F.visibleBirthList.toFinset phaseP old fresh phaseN dirF select := by
  classical
  intro core enlarged oldBan u raw num Js hJs mode old fresh phaseN phaseP dirF select ww aa S h
  unfold longNamedCataloguedEvent
  rw [hD]
  dsimp only
  rw [dite_eq_left hBound]
  exact ite_eq_left h

end
end JSP960.TrueFourCycle

