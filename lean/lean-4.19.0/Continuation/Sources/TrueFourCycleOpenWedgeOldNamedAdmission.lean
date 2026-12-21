module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeOldNamedFixedPlan
public import TrueFourCycleOpenWedgeOldFixedPlan
public import TrueFourCycleNativeLateLongChartAdmission
@[expose] public section

/-! Named pivots have no private terminal path to pay. The bookkeeping
can reuse the fixed-chart type by indexing its empty private branch with
an arbitrary typed address; no membership, read, or invocation of that
address is assumed. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity AnnotatedProgram MeasureTheory Set
open scoped List ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B L d : ℕ}
local instance (ban : Finset Offer) : DecidableEq (ScopeKeys g os B ban Bool) := Classical.decEq _

set_option maxHeartbeats 26000000 in
theorem literal_named_rejection_admits_one_old_and_named_plan_physical_parent
    (hinit : ∀ T∈os,Eligible g T)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i) (hL : 2≤L)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer) (q : ℕ)
    (hCap : q+q≤B) (hq : 0<q) (Js : List (ScopedStage Root g os B Bool)) (hJs : Js.length=6)
    (mode : Fin Js.length→Option Bool)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hCore : ∀ T∈os,faceEdges T⊆seed → ∃ j,(τ j).val=T)
    (hCore' : ∀ j,faceEdges (τ j).val⊆seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (hRoot : ∀ J∈Js,(physicalCall J.root).focus⊆seed ∧ J.root.history.back=[] ∧ J.root.parent=none)
    (hMode : ∀ j : Fin Js.length,
      (physicalCall Js[j.val].root).focus⊆{coneInitialPort v vs (mode j)})
    (x : ScopeKeys g os B ban Bool→ℝ) (hX : Function.Injective x) (hUnit : ∀ j,x j∈Icc (0:ℝ) 1)
    (hRaw : ∀ j : Fin Js.length,¬RawReach (x∘scopedStageClock seed ban Js[j.val]) catalog nextCall q
      Js[j.val].root Js[j.val].horizon)
    (assayBan : Finset Offer) (core : Finset Edge) (enlarged : Finset ℕ)
    (hSeed : seed⊆core) (hOldBan : ∀ T∈os,T∈assayBan↔faceEdges T⊆core)
    (κ : ℝ)
    (hPrice : ∀ e f : HostEdge g,e≠f→∀ p : Offer,p∈os→p∉(trimOffers os assayBan).toFinset→
      e.val∈faceEdges p→f.val∈faceEdges p→∀ s∈Icc (0:ℝ) 1,
      callMass (rootCall (os:=trimOffers os assayBan) (L:=B) () {e,f}) q s≤
        (4:ℝ≥0∞)*weightENN κ s)
    (num : EffectiveScopedBase g os B ban≃Fin d) (i : Fin d)
    (e : HostEdge g) (p : Address Unit g (trimOffers os ban) B)
    (y : OfferType os) (hPivot : num.symm i=.inl y)
    (legs : ∀ b : Bool,InitialActiveLinkLeg (Root:=Root) hinit ban v vs τ b x (num.symm i))
    (sf sp : Bool)
    (hF : (legs true).sx=scopedFullSelector num i sf)
    (hP : (legs false).sx=scopedPrefixSelector num (if sp then i.val else i.val+1))
    (hLeg : ∀ b,(physicalCall (legs b).root).focus={coneSpoke v vs (if b then 0 else Fin.last L)})
    (hDepth : ∀ b,(legs b).depth≤q+1)
    (M : Finset Edge) (hM : M.card≤20) (rows : Finset (ℕ×Edge)) (b : ℕ) :
    let l := (addressGateWord p).length
    let select := fixedExteriorFreshSelector num i sf sp
    let P := actualPresentation Root g os B hinit
    let guard := sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)
    let V := (scopedCatalogueAnswerHistory catalog seed ban q Js).stopAtMarkerGuard guard []
    let trace := (V.run x).1
    let hs : seed⊆within seen g.toFinset := hAll.symm ▸ Finset.Subset.rfl
    let hw (T : Offer) (ht : T∈os) : faceEdges T⊆g.toFinset :=
      fun e he=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T ht)) e (mem_faceEdges.mp he))
    let ww := fun a=>(decodedOldRosterWord (os:=os) seed ban rows M a).reverse
    let aa (u : M) := decodedOldRosterAttachment (os:=os) seed ban rows M e u.val
    let S := retainedInteriorRoster M ww aa
    ∀ H : Chronology P seen trace,
    let log := H.birthLog P hw hCanon hs
    extraSnapshot P seed seen trace=∅ → retainedPhysicalBirthRows log M=rows → M⊆log.ordinary →
    core=preplantRetainedPairs log (log.retainedBirths M) → b=(log.retainedBirths M).card →
    Chronology P enlarged trace → extraSnapshot P core enlarged trace=∅ →
    ∃ (namedPlan : LongConeNamedPlan L) (phaseCode : Fin 20→Fin 6),
      let old := longPlanOldSet namedPlan
      let fresh := longPlanFreshSet namedPlan
      let phaseN (j : old) := Fin.cast hJs.symm ((longPlanOldPhase namedPlan j.val).getD 0)
      let phaseP (j : M) := Fin.cast hJs.symm (decodeExteriorOldPhase M hM phaseCode j)
      let dirF (j : fresh) := ((longPlanFreshChoice namedPlan j.val).getD (false,false,false,false)).1
      L+b-554≤old.card+S.card+fresh.card ∧
      x∈actualLongFixedChartCell hinit v vs hv τ hτ seed seen ban q Js mode
        core enlarged assayBan κ e p l M rows phaseP old fresh phaseN dirF select := by
  classical
  intro l select P guard V trace hs hw ww aa S H log
    hClean hRows hMold hCoreEq hb hChron hZero
  let R := (V.queryProgram.run x).1
  let w := addressGateWord p
  let K := ↑(deepPrivateSlots l w.length)
  let deep := latePrivateEntrance e p l
  have hEmpty (j : K) : False := by
    have hi := j.property
    have hj := j.val.isLt
    change j.val∈deepPrivateSlots l w.length at hi
    simp only [deepPrivateSlots,Finset.mem_filter,Finset.mem_univ,true_and] at hi
    change w.length < j.val.val ∧ j.val.val+1<w.length at hi
    omega
  have hDeep : deep=∅ := by
    ext a
    simp [deep,latePrivateEntrance,l,w]
  have hReadDeep (i) (_hi : i∈R) :
      i∈outsideSelectedPrivateCones (Rep:=Bool) ban deep := by
    rw [hDeep]
    obtain ⟨a,u⟩ := i
    cases a <;> simp [outsideSelectedPrivateCones]
  let ter := solePrivateTerminal ban e p
  have hQ : q≤B := by omega
  have hGone (j : Fin L) : (τ j).val∈assayBan :=
    (hOldBan _ (List.mem_toFinset.mp (τ j).property)).mpr ((hCore' j).trans hSeed)
  have hTer : ∀ f y,num.symm i=.inr (f,y) → List.IsPrefix (addressGateWord y) (ter f) := by
    rw [hPivot]
    intro a b h
    cases h
  obtain ⟨plan,hApart,hNamedBudget,hTag,⟨cn,hNamedOld,hNN⟩,hNamedPrice,hNamedOrder,
    hNamedNew,hNewOrder,hNamedRead⟩ := actual_long_chart_named_parts_have_a_common_fixed_plan_physical_parent
    hinit v vs hv hL τ hτ seed seen ban q hQ Js hJs mode hCanon hAll hCore hCore' hBan hRoot hMode
    x hRaw assayBan hGone κ hPrice num i ter hTer legs sf sp hF hP hLeg hDepth
  let old := longPlanOldSet plan
  let fresh := longPlanFreshSet plan
  let phaseN (j : old) := Fin.cast hJs.symm ((longPlanOldPhase plan j.val).getD 0)
  let dirF (j : fresh) := ((longPlanFreshChoice plan j.val).getD (false,false,false,false)).1
  let dirO (j : old) := (mode (phaseN j)).getD false
  let live := named_cone_host_ports_live hinit v vs hv τ hτ
  let pn (j : old) : ScopeKeys g os B ban Bool := (.inl (τ j.val),Js[(phaseN j).val].select (τ j.val).val)
  let an (j : old) := scopedStageClock seed ban Js[(phaseN j).val]
  let dn (j : old) := decodedNamedOldConeReset (os:=os) (B':=B) v vs live assayBan (dirO j) j.val
  let tag (z : fresh×Bool) := canonicalConePaidTag v vs (dirF z.1) z.1.val (live (dirF z.1) z.1.val) z.2
  let ports := Finset.univ.image tag
  let named := @Finset.image _ _ (Classical.decEq _)
    (fun j : fresh=>(τ j.val,select (dirF j) (.inl (τ j.val)))) Finset.univ
  let read := outsideSelectedNamedAndPrivateCones (B:=B) ban (singletonEntranceScope ban ports∪deep) named
  have hRead (u) (hu : u∈R) : u∈read := old_scope_membership_combines_two_independent_reservations
    ban _ deep named u (hNamedRead u hu) (hReadDeep u hu)
  obtain ⟨phaseCode,hOldBudget,hPGone,hPins,hPay,hOOrder,hCell⟩ :=
    actual_long_chart_has_one_admitted_old_program_physical_parent hinit seed seen ban q hCap hq Js hJs hCanon hAll hBan
    hRoot x hRaw M hM rows e assayBan core enlarged hSeed hOldBan read pn an cn dn hNN κ hNamedPrice
    hPrice H hClean hRows hMold hCoreEq hChron hZero hRead hNamedOld
  refine ⟨plan,phaseCode,?_,hX,hUnit,hTag,hPGone,hPins,hPay,hCell,
    (fun i=>(hEmpty i).elim),(fun i=>(hEmpty i).elim),hNamedNew,
    (fun i=>(hEmpty i).elim),hNamedOrder,hOOrder,hNewOrder,(fun i=>(hEmpty i).elim)⟩
  have hb' : b≤S.card+2*M.card+M.card^2 := hb ▸ hOldBudget
  simp only [S] at hb' ⊢
  have hquad : M.card^2≤400 := by
    have h := Nat.pow_le_pow_left hM 2
    exact h
  omega

end
end JSP960.TrueFourCycle

