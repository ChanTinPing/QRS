module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeOldExteriorAdmission
public import TrueFourCycleNativeLateLongChartAdmission
public import TrueFourCycleNativeLateLongExteriorCovered
public import TrueFourCycleNativeInitialActualBraceLegs
@[expose] public section

/-! The literal rejected long-cone exterior score has one
actually admitted chart. The third root stays a passive closure
root, so neither its path nor a separate pivot is enumerated. -/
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

set_option maxHeartbeats 29000000 in
theorem actual_rejected_long_cone_ordinary_pivot_has_paid_deck_entry_physical_parent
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
    (e : HostEdge g) (p : Address Unit g (trimOffers os ban) B)
    (q : ℕ) (hCap : q+q≤B) (hq : 0<q) (D : ℕ) (κ : ℝ)
    (hRows : ∀ e',((physicalCatalog g (trimOffers os ban).toFinset
      (fun T hT=>hinit T ((mem_trim_iff os ban T).mp (List.mem_toFinset.mp hT)).1)).offers e').card≤D)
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
    let u : EffectiveScopedBase g os B ban := .inr (e,p)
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
    ∃ (b s : ℕ) (flag : Bool) (code : CappedShapeCode n seed.card b 0 1 (19+flag.toNat))
      (plan : LongExteriorPlans seed L) (F : LabelledPlane PhysicalShapeNode) (M X : Finset Edge)
      (z : Option Edge) (oldWord word : List (OfferType (trimOffers os ban))) (l : ℕ),
      ∃ (hM : M.card≤20) (hJs : Js.length=6),
      let old := longPlanOldSet plan.2.1
      let fresh := longPlanFreshSet plan.2.1
      let phaseN (j : old) := Fin.cast hJs.symm ((longPlanOldPhase plan.2.1 j.val).getD 0)
      let phaseP (j : M) := Fin.cast hJs.symm (decodeExteriorOldPhase M hM plan.2.2.1 j)
      let dirF (j : fresh) := ((longPlanFreshChoice plan.2.1 j.val).getD (false,false,false,false)).1
      let select := fixedExteriorFreshSelector num (num u) plan.2.2.2.1 plan.2.2.2.2
      let enlarged := lateDecodedSeen seen F
      let core := F.decodedScaffold seed ∅
      let oldBan := os.toFinset.filter (fun T=>faceEdges T⊆core)
      let ww := fun a=>(decodedOldRosterWord (os:=os) seed ban F.visibleBirthList.toFinset M a).reverse
      let aa (a : M) := decodedOldRosterAttachment (os:=os) seed ban F.visibleBirthList.toFinset M e a.val
      let S := retainedInteriorRoster M ww aa
      b≤(19+flag.toNat)*(q+1) ∧ s≤q ∧
      X.card=seed.card+1+2*(b+1) ∧ X⊆g.toFinset ∧
      longExteriorCardDeck seed seen ban code plan.1=some
        (⟨F,M,X,e,z,oldWord,l⟩ : TetraExteriorChartData g os ban) ∧
      word∈longExteriorSheetWords (g:=g) (os:=os) (B:=B) seed seen ban code plan.1 s D ∧
      longExteriorDeckMarker seed seen ban code plan.1 word=some (.inr (e,p)) ∧
      within enlarged g.toFinset=core ∧ seed⊆core ∧
      (∀ f,(incidence (os.toFinset\(trimOffers os oldBan).toFinset) f).card≤44) ∧
      L+b+s-557≤old.card+S.card+fresh.card+(deepPrivateSlots l (addressGateWord p).length).card ∧
      x∈actualLongFixedChartCell hinit v vs hv τ hτ seed seen ban q Js mode core enlarged oldBan κ
        e p l M F.visibleBirthList.toFinset phaseP old fresh phaseN dirF select := by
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
  have hStart (j : Fin 3) : (R j).history.back=[] := rfl
  have hSup (j : Fin 3) : supportedFocus (R j) := by
    by_cases h0 : j=0 <;> by_cases h1 : j=1 <;> simp [R,rootCall,supportedFocus,h0,h1]
  let J := Js.map (fromScopedStage seed ban x)
  have hRaw' (j : Fin J.length) : ¬RawReach J[j.val].get catalog nextCall q J[j.val].root J[j.val].cutoff := by
    let j' : Fin Js.length := Fin.cast (List.length_map _) j
    have hAt : J[j.val]=fromScopedStage seed ban x Js[j'.val] := List.getElem_map _
    rw [hAt]
    exact hRaw j'
  obtain ⟨b,s,flag,code,outer,F,M,X,z,wOld,w,l,hB,hS,hS',hCode,hSize,hSub,hData,hM,hWidth,hW,hMark,
    hEnlarge,hSeedCore,hBan',_,hOld,hRead,hCats,hShape,hRowsNew,_,hRowsOrder⟩ :=
    actual_marked_long_exterior_rejection_is_covered_by_finite_chart hinit seed seen ban offers hCanon hN hAll
      hBan hSeed hSparse hInitial phys localOrd e p q hCap D hRows R t hFocus hStart hSup x hX hq
      mark hFail hRaw' hReal hNon
  have hBanNamed (T : Offer) (hT : T∈os) : T∈ban↔∃ j,(τ j).val=T :=
    ⟨fun h=>hCore _ hT ((hBan _ hT).mp h),fun h=>by obtain ⟨j,rfl⟩ := h; exact (hBan _ hT).mpr (hCore' _)⟩
  obtain ⟨legs,sf,sp,hFA,_,hPA,_,hD,hLeg⟩ :=
    actual_open_link_nonzero_brace_refines_to_the_two_endpoint_legs hinit ban v vs hv hL τ hτ hBanNamed x
      num (num u) q e₀ e₁ e₂ hE₀ hE₁ hE₂ (r 0) (r 1) (r 2) (t 0) (t 1) (t 2)
      (by simpa only [Equiv.symm_apply_apply] using hReal 0)
      (by simpa only [Equiv.symm_apply_apply] using hReal 1) hNon
  have hRoot (A) (hA : A∈Js) : (physicalCall A.root).focus⊆seed ∧ A.root.history.back=[]∧A.root.parent=none := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hA
    exact ⟨hFocus _,rfl,rfl⟩
  let core := F.decodedScaffold seed ∅
  let enlarged := lateDecodedSeen seen F
  let oldBan := os.toFinset.filter (fun T=>faceEdges T⊆core)
  obtain ⟨H,hOldRows,hOrd,hCoreEq,hOldSize,hEx,hClean,hChron,hZero⟩ := hOld
  have hTrim := literal_old_long_core_chart_has_uniform_trim hinit v vs hv τ hτ seed seen hCanon hAll
    hCore M hM oldBan core hBan' (V.run x).1 H hEx hCoreEq
  obtain ⟨named,phase,hBudget,hCell⟩ := literal_actual_long_chart_admits_a_single_paid_plan_physical_parent
    hinit v vs hv hL τ hτ seed seen ban q hCap hq Js hJs mode hCanon hAll hCore hCore' hBan hRoot
    (fun j=>by
      rw [show (physicalCall Js[j.val].root).focus={coneInitialPort v vs (mode j)} from hModes.1 j]) x hX hUnit hRaw oldBan core enlarged hSeedCore hBan' κ (hPrice oldBan hTrim)
    num (num u) e p (num.symm_apply_apply u) legs sf sp hFA hPA hLeg
    (fun j=>by rw [hD]; omega) l M hM F.visibleBirthList.toFinset b s hS'
    H hClean hOldRows hOrd hCoreEq hOldSize hChron hZero hRead hCats hShape hRowsNew hRowsOrder
  obtain ⟨hD,hW',hMk⟩ := long_exterior_deck_replays_matching_sheet seed seen ban code outer F M X e p z
    wOld w l s D hCode hData hW hWidth hMark
  refine ⟨b,s,flag,code,(outer,named,phase,sf,sp),F,M,X,z,wOld,w,l,hM,hJs,hB,hS,hSize,hSub,hD,hW',
    hMk,hEnlarge,hSeedCore,hTrim,?_,hCell⟩
  simpa only [Fintype.card_coe] using hBudget

end
end JSP960.TrueFourCycle

