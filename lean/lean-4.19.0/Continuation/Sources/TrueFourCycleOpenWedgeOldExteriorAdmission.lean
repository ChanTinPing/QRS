module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeOldNamedFixedPlan
public import TrueFourCycleOpenWedgeOldFixedPlan
public import TrueFourCycleNativeLateLongChartCell
public import TrueFourCycleNativeLateLongNamedFixedPlan
@[expose] public section

/-! A true stopped diagram and its two actual routed endpoint
legs supply the full deterministic paid chart. The finite plan
is selected only by a union; no conditional law is changed. -/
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

private theorem combined_exterior_payment_depth
    (L b s old fresh retained deep : ℕ)
    (hNamed : L ≤ old+fresh+114) (hDepth : b+s-443 ≤ retained+deep) :
    L+b+s-557 ≤ old+retained+fresh+deep := by
  apply Nat.sub_le_iff_le_add.mpr
  calc
    L+b+s = L+(b+s) := Nat.add_assoc _ _ _
    _ ≤ (old+fresh+114)+(retained+deep+443) :=
      Nat.add_le_add hNamed (Nat.sub_le_iff_le_add.mp hDepth)
    _ = old+retained+fresh+deep+(114+443) := by ac_rfl
    _ = _ := rfl

set_option maxHeartbeats 26000000 in
theorem literal_actual_long_chart_admits_a_single_paid_plan_physical_parent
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
    (hPivot : num.symm i=.inr (e,p))
    (legs : ∀ b : Bool,InitialActiveLinkLeg (Root:=Root) hinit ban v vs τ b x (num.symm i))
    (sf sp : Bool)
    (hF : (legs true).sx=scopedFullSelector num i sf)
    (hP : (legs false).sx=scopedPrefixSelector num (if sp then i.val else i.val+1))
    (hLeg : ∀ b,(physicalCall (legs b).root).focus={coneSpoke v vs (if b then 0 else Fin.last L)})
    (hDepth : ∀ b,(legs b).depth≤q+1)
    (l : ℕ) (M : Finset Edge) (hM : M.card≤20) (rows : Finset (ℕ×Edge))
    (b s : ℕ) (hS : s≤(addressGateWord p).length-(l-1)) :
    let w := addressGateWord p
    let K := ↑(deepPrivateSlots l w.length)
    let a := canonicalDeepPrivateAddress (B:=B) ban e l w
    let markP (j : K) : ScopeKeys g os B ban Bool := (.inr (e,a j),false)
    let deep := latePrivateEntrance e p l
    let select := fixedExteriorFreshSelector num i sf sp
    let P := actualPresentation Root g os B hinit
    let guard := sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)
    let V := (scopedCatalogueAnswerHistory catalog seed ban q Js).stopAtMarkerGuard guard []
    let trace := (V.run x).1
    let R := (V.queryProgram.run x).1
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
    (∀ i∈R,i∈outsideSelectedPrivateCones (Rep:=Bool) ban deep) →
    (∀ i : K,a i∈catalog (a i).1 ∧ supportedFocus (a i).1 ∧ (nextCall (a i)).history.back.length+q≤B) →
    (∀ i : K,(callStem (nextCall (a i))).length=i.val.val+1 ∧
      callStem (nextCall (a i))<+:w ∧ w.take (l+1)<+:addressGateWord (a i) ∧
      w.take (l+1)<+:callStem (nextCall (a i)) ∧
      (e,w.take (l+1))∈deep ∧ addressGateWord (a i)<+:w) →
    (∀ j : K,privateRowPass (retainedSideCatalog {w} (attachCallTag e (nextCall (a j))))
      q (x (markP j)) (fun o=>x (taggedAttachmentScopeEmbedding ban (o,false)))) →
    (∀ j k : K,j.val.val < k.val.val→ x (markP k)<x (markP j)) →
    ∃ (namedPlan : LongConeNamedPlan L) (phaseCode : Fin 20→Fin 6),
      let old := longPlanOldSet namedPlan
      let fresh := longPlanFreshSet namedPlan
      let phaseN (j : old) := Fin.cast hJs.symm ((longPlanOldPhase namedPlan j.val).getD 0)
      let phaseP (j : M) := Fin.cast hJs.symm (decodeExteriorOldPhase M hM phaseCode j)
      let dirF (j : fresh) := ((longPlanFreshChoice namedPlan j.val).getD (false,false,false,false)).1
      L+b+s-557≤old.card+S.card+fresh.card+Fintype.card K ∧
      x∈actualLongFixedChartCell hinit v vs hv τ hτ seed seen ban q Js mode
        core enlarged assayBan κ e p l M rows phaseP old fresh phaseN dirF select := by
  classical
  intro w K a markP deep select P guard V trace R hs hw ww aa S H log
    hClean hRows hMold hCoreEq hb hChron hZero hDeepRead hCats hShape hDeepRows hDeepOrder
  let ter := solePrivateTerminal ban e p
  have hQ : q≤B := by omega
  have hGone (j : Fin L) : (τ j).val∈assayBan :=
    (hOldBan _ (List.mem_toFinset.mp (τ j).property)).mpr ((hCore' j).trans hSeed)
  have hTer : ∀ f y,num.symm i=.inr (f,y) → List.IsPrefix (addressGateWord y) (ter f) := by
    rw [hPivot]
    exact sole_private_terminal_reserves_mark ban e p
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
    ban _ deep named u (hNamedRead u hu) (hDeepRead u hu)
  obtain ⟨phaseCode,hOldBudget,hPGone,hPins,hPay,hOOrder,hCell⟩ :=
    actual_long_chart_has_one_admitted_old_program_physical_parent hinit seed seen ban q hCap hq Js hJs hCanon hAll hBan
    hRoot x hRaw M hM rows e assayBan core enlarged hSeed hOldBan read pn an cn dn hNN κ hNamedPrice
    hPrice H hClean hRows hMold hCoreEq hChron hZero hRead hNamedOld
  refine ⟨plan,phaseCode,?_,hX,hUnit,hTag,hPGone,hPins,hPay,hCell,hCats,hShape,hNamedNew,hDeepRows,
    hNamedOrder,hOOrder,hNewOrder,hDeepOrder⟩
  have hDepth := tetra_exterior_fixed_payment_depth M.card b s S.card l w.length hM (hb ▸ hOldBudget) hS
  have hK : Fintype.card K=(deepPrivateSlots l w.length).card := Fintype.card_coe _
  rw [hK]
  exact combined_exterior_payment_depth L b s old.card fresh.card S.card _ hNamedBudget hDepth

end
end JSP960.TrueFourCycle

