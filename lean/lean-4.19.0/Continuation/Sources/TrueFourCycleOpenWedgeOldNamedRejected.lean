module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeOldNamedAdmission
public import TrueFourCycleNativeLateLongNamedChartAdmission
public import TrueFourCycleNativeLateLongNamedOldCover
public import TrueFourCycleNativeInitialActualBraceLegs
@[expose] public section

/-! A true rejected named-pivot brace has one decoded labelled
forest cover and one ordered plan. The chosen named index is given;
no physical type or private path is added to the parameter count. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Visits
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity AnnotatedProgram MeasureTheory Set
open scoped List ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {n B L m d : ℕ}
local instance (ban : Finset Offer) : DecidableEq (ScopeKeys g os B ban Bool) := Classical.decEq _

set_option maxHeartbeats 28000000 in
theorem actual_rejected_long_named_pivot_has_paid_chart_physical_parent
    (hinit : ∀ T∈os,Eligible g T)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i) (hL : 2≤L)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (seed : Finset Edge) (seen : Finset ℕ) (ban offers : Finset Offer)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hN : ∀ e∈g.toFinset,e.2<n)
    (hAll : within seen g.toFinset=seed)
    (hCore : ∀ T∈os,faceEdges T⊆seed → ∃ j,(τ j).val=T)
    (hCore' : ∀ j,faceEdges (τ j).val⊆seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (hSeed : 0<seed.card) (hSparse : ∀ V,(within V seed).card≤2*V.card) (hInitial : seen.card≤2*seed.card)
    (phys : OfferType os≃Fin m) (localOrd : EffectiveScopedBase g os B ban≃Fin d)
    (y : Fin L) (dummy : Address Unit g (trimOffers os ban) B)
    (q : ℕ) (hCap : q+q≤B) (hq : 0<q) (κ : ℝ)
    (hPrice : ∀ aBan : Finset Offer,
      (∀ f,(incidence (os.toFinset\(trimOffers os aBan).toFinset) f).card≤44) →
      ∀ e f : HostEdge g,e≠f→∀ p : Offer,p∈os→p∉(trimOffers os aBan).toFinset→
        e.val∈faceEdges p→f.val∈faceEdges p→∀ u∈Icc (0:ℝ) 1,
          callMass (rootCall (os:=trimOffers os aBan) (L:=B) () {e,f}) q u≤(4:ℝ≥0∞)*weightENN κ u)
    (e₀ e₁ e₂ : HostEdge g)
    (hE₀ : e₀.val=coneSpoke v vs 0) (hE₁ : e₁.val=coneSpoke v vs (Fin.last L))
    (hE₂ : e₂.val=conePathClosure vs)
    (hPort : ∀ j : Fin 3,coneInitialPort v vs (canonicalSixConeMode j)∈seed)
    (r : Fin 3→Root) (t : Fin 3→ℝ)
    (x : ScopeKeys g os B ban Bool→ℝ) (hX : Function.Injective x) (hUnit : ∀ j,x j∈Icc (0:ℝ) 1) :
    let R (j : Fin 3) : Call Root g os B := rootCall (r j) (if j=0 then {e₀} else if j=1 then {e₁} else {e₂})
    let u : EffectiveScopedBase g os B ban := .inl (τ y)
    let raw := rawMarkerOf (g:=g) (os:=os) (B:=B) ban
    let num := groupedClockOrdinal raw phys localOrd
    let Js := sixGroupedPhysicalStages phys (raw u) R t
    let mode := sixPhysicalConeMode phys (raw u) R t
    let P := actualPresentation Root g os B hinit
    let V := (scopedCatalogueAnswerHistory catalog seed ban q Js).stopAtMarkerGuard
      (sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)) []
    let f (j : Fin 3) := routedBraceScore ban num q (R j) (t j)
    let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let next := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let key := realRoutedEffectiveKey (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    ∀ mark, (V.run x).2=.inr mark →
    (∀ j : Fin Js.length,¬RawReach (x∘scopedStageClock seed ban Js[j.val]) catalog nextCall q
      Js[j.val].root Js[j.val].horizon) →
    (∀ j s,¬RawReach (masterScoreSelector x s∘key) cat next q (.inl (R j)) (t j)) →
    activePassiveBrace (num u) (f 0) (f 1) (f 2) (ordinalMasterTape num x)≠0 →
    ∃ (b : ℕ) (code : CappedShapeCode n seed.card b 0 1 19)
      (plan : LongConeNamedPlan L×(Fin 20→Fin 6)×Bool×Bool)
      (F : LabelledPlane PhysicalShapeNode) (M X : Finset Edge),
      ∃ (hM : M.card≤20) (hJs : Js.length=6),
      let old := longPlanOldSet plan.1
      let fresh := longPlanFreshSet plan.1
      let phaseN (j : old) := Fin.cast hJs.symm ((longPlanOldPhase plan.1 j.val).getD 0)
      let phaseP (j : M) := Fin.cast hJs.symm (decodeExteriorOldPhase M hM plan.2.1 j)
      let dirF (j : fresh) := ((longPlanFreshChoice plan.1 j.val).getD (false,false,false,false)).1
      let select := fixedExteriorFreshSelector num (num u) plan.2.2.1 plan.2.2.2
      let enlarged := lateDecodedSeen seen F
      let core := F.decodedScaffold seed ∅
      let oldBan := os.toFinset.filter (fun T=>faceEdges T⊆core)
      let ww := fun a=>(decodedOldRosterWord (os:=os) seed ban F.visibleBirthList.toFinset M a).reverse
      let aa (a : M) := decodedOldRosterAttachment (os:=os) seed ban F.visibleBirthList.toFinset M e₂ a.val
      let S := retainedInteriorRoster M ww aa
      b≤19*(q+1) ∧
      decodeCappedShape seed seen code=some (F,M,X) ∧ X.card=seed.card+1+2*(b+1) ∧ X⊆g.toFinset ∧
      within enlarged g.toFinset=core ∧ seed⊆core ∧
      (∀ f,(incidence (os.toFinset\(trimOffers os oldBan).toFinset) f).card≤44) ∧
      L+b-554≤old.card+S.card+fresh.card ∧
      x∈actualLongFixedChartCell hinit v vs hv τ hτ seed seen ban q Js mode core enlarged oldBan κ
        e₂ dummy (addressGateWord dummy).length M F.visibleBirthList.toFinset phaseP old fresh phaseN dirF select := by
  classical
  intro R u raw num Js mode P V f cat next key mark hFail hRaw hReal hNon
  have hJs : Js.length=6 := List.length_ofFn
  have hModes := six_physical_cone_mode_reads_only_its_literal_root (B:=B) v vs phys (raw u)
    e₀ e₁ e₂ hE₀ hE₁ hE₂ r t
  have hQ : q≤B := by omega
  have hFocus (j : Fin 3) : (physicalCall (R j)).focus⊆seed := by
    have h := hPort j
    by_cases h0 : j=0 <;> by_cases h1 : j=1 <;>
      simpa [R,physicalCall,physicalFocus,rootCall,canonicalSixConeMode,coneInitialPort,h0,h1,hE₀,hE₁,hE₂] using h
  have hRoot (A) (hA : A∈Js) : (physicalCall A.root).focus⊆seed ∧ A.root.history.back=[]∧A.root.parent=none := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hA
    exact ⟨hFocus _,rfl,rfl⟩
  obtain ⟨b,code,F,M,X,hB,hM,hCode,hSize,hSub,hOld,hWithin,hSeedCore,hChron,hZero⟩ :=
    actual_long_stopped_exterior_has_old_only_cover hinit seed seen ban offers hCanon hN hAll hBan
      hSeed hSparse hInitial e₂ q hQ Js (fun A hA=>⟨(hRoot A hA).1,(hRoot A hA).2.1⟩)
      x mark hFail
  have hBanNamed (T : Offer) (hT : T∈os) : T∈ban↔∃ j,(τ j).val=T :=
    ⟨fun h=>hCore _ hT ((hBan _ hT).mp h),fun h=>by obtain ⟨j,rfl⟩ := h; exact (hBan _ hT).mpr (hCore' _)⟩
  obtain ⟨legs,sf,sp,hFA,_,hPA,_,hD,hLeg⟩ :=
    actual_open_link_nonzero_brace_refines_to_the_two_endpoint_legs hinit ban v vs hv hL τ hτ hBanNamed x
      num (num u) q e₀ e₁ e₂ hE₀ hE₁ hE₂ (r 0) (r 1) (r 2) (t 0) (t 1) (t 2)
      (by simpa only [Equiv.symm_apply_apply] using hReal 0)
      (by simpa only [Equiv.symm_apply_apply] using hReal 1) hNon
  let core := F.decodedScaffold seed ∅
  let enlarged := lateDecodedSeen seen F
  let oldBan := os.toFinset.filter (fun T=>faceEdges T⊆core)
  have hBan' : ∀ T∈os,T∈oldBan↔faceEdges T⊆core := by
    intro T hT
    simp only [oldBan,Finset.mem_filter,List.mem_toFinset.mpr hT,true_and]
  obtain ⟨H,hOldRows,hOrd,hCoreEq,hOldSize,hEx,hClean⟩ := hOld
  have hM' : M.card≤20 := hM.trans (by decide)
  have hTrim := literal_old_long_core_chart_has_uniform_trim hinit v vs hv τ hτ seed seen hCanon hAll
    hCore M hM' oldBan core hBan' (V.run x).1 H hEx hCoreEq
  obtain ⟨named,phase,hBudget,hCell⟩ := literal_named_rejection_admits_one_old_and_named_plan_physical_parent
    hinit v vs hv hL τ hτ seed seen ban q hCap hq Js hJs mode hCanon hAll hCore hCore' hBan hRoot
    (fun j=>by rw [show (physicalCall Js[j.val].root).focus={coneInitialPort v vs (mode j)} from hModes.1 j]) x hX hUnit hRaw
    oldBan core enlarged hSeedCore hBan' κ (hPrice oldBan hTrim)
    num (num u) e₂ dummy (τ y) (num.symm_apply_apply u) legs sf sp hFA hPA hLeg
    (fun j=>by rw [hD]; omega) M hM' F.visibleBirthList.toFinset b H hClean hOldRows hOrd hCoreEq hOldSize hChron hZero
  exact ⟨b,code,(named,phase,sf,sp),F,M,X,hM',hJs,hB,hCode,hSize,hSub,hWithin,hSeedCore,hTrim,hBudget,hCell⟩

end
end JSP960.TrueFourCycle
