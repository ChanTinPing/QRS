module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeOneChartMass
public import TrueFourCycleNativeLateLongExteriorCatalogued
@[expose] public section

/-! Every catalogue entry that can be selected by a true
rejected long-cone clock has the same mass budget for its two
lengths, even if different plans retain different counts. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity AnnotatedProgram MeasureTheory Set
open scoped List ENNReal
noncomputable section
set_option maxRecDepth 4096
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {n B L m d b C : ℕ} [Fintype Root]
local instance (ban : Finset Offer) : DecidableEq (ScopeKeys g os B ban Bool) := Classical.decEq _

set_option maxHeartbeats 25000000 in
theorem long_exterior_catalogued_uniform_mass_at_tags
    (hinit : ∀ T∈os,Eligible g T)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i) (hL : 0<L)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (q : ℕ) (κ : ℝ) (hκ : 1024≤κ)
    (phys : OfferType os≃Fin m) (localOrd : EffectiveScopedBase g os B ban≃Fin d)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (hCap : q+q≤B) (hq : 0<q)
    (hRoot : ∀ i,(physicalCall (r i)).focus⊆seed ∧ (r i).history.back=[] ∧ (r i).parent=none)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (hN : ∀ j,faceEdges (τ j).val⊆seed)
    (code : CappedShapeCode n seed.card b 0 1 C) (j : LongExteriorPlans seed L)
    (Y : List (OfferType (trimOffers os ban))) (s : ℕ)
    (hw : ∀ T∈(trimOffers os ban).toFinset,Eligible g T)
    (hC : let C := physicalCatalog g (trimOffers os ban).toFinset hw
      ∀ n∈({q,q+1}:Finset ℕ),∀ e p,p∈C.offers e→∀ s∈Icc (0:ℝ) 1,
        C.omit (C.depthHit n) e p s≤2*benchmark κ s)
    (hS : ∀ (j : Fin L) (dir b : Bool) (u : ℝ),u∈Icc (0:ℝ) 1 →
      let live := named_cone_host_ports_live hinit v vs hv τ hτ
      let f := canonicalConePaidTag v vs dir j (live dir j) b
      (callMass (rootCall (os:=trimOffers os ban) (L:=B) f {f}) (q+1) u).toReal≤2*benchmark κ u) :
    let α := paidWindowMass κ 1
    let pay := L+b+s-557
    ((PriorityClockLaw.clockMeasure clockMeasure)
      (longExteriorCataloguedEvent hinit v vs hv τ hτ seed seen ban q κ phys localOrd r t code j Y s)).toReal ≤
      Real.exp 464*(464:ℝ)^(L+b+s)*(α^pay/(pay.factorial:ℝ)) := by
  classical
  intro α pay
  have hα := (paid_window_small_on_unit hκ (by norm_num : (1:ℝ)∈Icc 0 1)).1
  have hα₁ : α≤1 := (paid_window_small_on_unit hκ (by norm_num : (1:ℝ)∈Icc 0 1)).2.trans (by norm_num)
  have hNon : 0≤Real.exp 464*(464:ℝ)^(L+b+s)*(α^pay/(pay.factorial:ℝ)) := by positivity
  unfold longExteriorCataloguedEvent
  split
  next D e p hD hP =>
    dsimp only
    split
    next hM =>
      split
      next hGood =>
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
        let phaseP (i : D.marks) := Fin.cast hJs.symm (decodeExteriorOldPhase D.marks hM j.2.2.1 i)
        let dirF (i : fresh) := ((longPlanFreshChoice j.2.1 i.val).getD (false,false,false,false)).1
        let select := fixedExteriorFreshSelector num (num u) j.2.2.2.1 j.2.2.2.2
        let E := actualLongFixedChartCell hinit v vs hv τ hτ seed seen ban q Js mode core enlarged oldBan κ
          e p D.seam D.marks D.plane.visibleBirthList.toFinset phaseP old fresh phaseN dirF select
        let ww := fun a=>(decodedOldRosterWord (os:=os) seed ban D.plane.visibleBirthList.toFinset D.marks a).reverse
        let aa (a : D.marks) := decodedOldRosterAttachment (os:=os) seed ban D.plane.visibleBirthList.toFinset D.marks e a.val
        let S := retainedInteriorRoster D.marks ww aa
        let K := ↑(deepPrivateSlots D.seam (addressGateWord p).length)
        let dim := Fintype.card ((old⊕S)⊕(fresh⊕K))
        have hSL : ∀ J∈Js,(physicalCall J.root).focus⊆seed ∧ J.root.history.back=[] ∧ J.root.parent=none := by
          intro J hJ
          unfold Js sixGroupedPhysicalStages at hJ
          obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hJ
          exact hRoot (sixSelectorRoot i)
        have hAB : ∀ T∈os,T∈oldBan↔faceEdges T⊆core := by
          intro T hT
          exact (Finset.mem_filter.trans (and_iff_right (List.mem_toFinset.mpr hT)))
        have hABI (T) (hT : T∈oldBan) : faceEdges T⊆core := (Finset.mem_filter.mp hT).2
        have hFixed := one_fixed_actual_long_chart_mass_at_tags hinit v vs hv hL τ hτ seed seen ban q hCap hq Js hJs mode
          hSL hCanon hAll hBan core enlarged hGood.1 hGood.2.1 oldBan hAB hABI hN κ hκ hw hC hS e p
          D.seam D.marks hM D.plane.visibleBirthList.toFinset phaseP old fresh phaseN dirF select E
          (fun x hx=>hx)
        have hPaid : L+b+s-557≤dim := by
          simpa only [dim,Fintype.card_sum,Fintype.card_coe,add_assoc,add_comm,add_left_comm] using hGood.2.2.2
        exact hFixed.trans (long_chamber_price_after_bounded_missing_marks dim L b s α hα hα₁ hPaid)
      next _ => simpa only [measure_empty,ENNReal.toReal_zero] using hNon
    next _ => simpa only [measure_empty,ENNReal.toReal_zero] using hNon
  all_goals simpa only [measure_empty,ENNReal.toReal_zero] using hNon

end
end JSP960.TrueFourCycle

