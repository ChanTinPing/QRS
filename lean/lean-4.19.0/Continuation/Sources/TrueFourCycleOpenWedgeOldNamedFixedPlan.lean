module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeOldNamedBank
public import TrueFourCycleNativeLateLongFullPlan
public import TrueFourCycleNativeLateLongChartTrim
public import TrueFourCycleNativeLateLongScopeUnion
public import TrueFourCycleNativeLateLongSixModes
@[expose] public section

/-! A named plan selects both paid banks on the literal same
tape. The only global selector choices are the two original
brace orientations; no off-core label is encoded. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity AnnotatedProgram MeasureTheory Set
open scoped List ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B L d : ℕ}
local instance (ban : Finset Offer) : DecidableEq (ScopeKeys g os B ban Bool) := Classical.decEq _

set_option maxHeartbeats 14500000 in
theorem actual_long_chart_named_parts_have_a_common_fixed_plan_physical_parent
    (hinit : ∀ T∈os,Eligible g T)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i) (hL : 2≤L)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer) (q : ℕ)
    (hQ : q≤B) (Js : List (ScopedStage Root g os B Bool)) (hJs : Js.length=6)
    (mode : Fin Js.length→Option Bool)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hCore : ∀ T∈os,faceEdges T⊆seed → ∃ j,(τ j).val=T)
    (hCore' : ∀ j,faceEdges (τ j).val⊆seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (hRoot : ∀ J∈Js,(physicalCall J.root).focus⊆seed ∧ J.root.history.back=[] ∧ J.root.parent=none)
    (hMode : ∀ j : Fin Js.length,
      (physicalCall Js[j.val].root).focus⊆{coneInitialPort v vs (mode j)})
    (x : ScopeKeys g os B ban Bool→ℝ)
    (hRaw : ∀ j : Fin Js.length,¬RawReach (x∘scopedStageClock seed ban Js[j.val]) catalog nextCall q
      Js[j.val].root Js[j.val].horizon)
    (assayBan : Finset Offer) (hGone : ∀ j,(τ j).val∈assayBan) (κ : ℝ)
    (hPrice : ∀ e f : HostEdge g,e≠f→∀ p : Offer,p∈os→p∉(trimOffers os assayBan).toFinset→
      e.val∈faceEdges p→f.val∈faceEdges p→∀ s∈Icc (0:ℝ) 1,
      callMass (rootCall (os:=trimOffers os assayBan) (L:=B) () {e,f}) q s≤
        (4:ℝ≥0∞)*weightENN κ s)
    (num : EffectiveScopedBase g os B ban≃Fin d) (i : Fin d)
    (ter : HostEdge g→List (OfferType (trimOffers os ban)))
    (hTer : ∀ e a,num.symm i=.inr (e,a) → List.IsPrefix (addressGateWord a) (ter e))
    (legs : ∀ b : Bool,InitialActiveLinkLeg (Root:=Root) hinit ban v vs τ b x (num.symm i))
    (sf sp : Bool)
    (hF : (legs true).sx=scopedFullSelector num i sf)
    (hP : (legs false).sx=scopedPrefixSelector num (if sp then i.val else i.val+1))
    (hLeg : ∀ b,(physicalCall (legs b).root).focus={coneSpoke v vs (if b then 0 else Fin.last L)})
    (hDepth : ∀ b,(legs b).depth≤q+1) :
    let P := actualPresentation Root g os B hinit
    let G := (scopedCatalogueAnswerHistory catalog seed ban q Js).stopAtMarkerGuard
      (sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)) []
    let oldTrace := (G.run x).1
    let R := (G.queryProgram.run x).1
    let live := named_cone_host_ports_live hinit v vs hv τ hτ
    let s := fixedExteriorFreshSelector num i sf sp
    ∃ (plan : LongConeNamedPlan L),
      let old := longPlanOldSet plan
      let fresh := longPlanFreshSet plan
      let phase (j : old) := Fin.cast hJs.symm ((longPlanOldPhase plan j.val).getD 0)
      let dirO (j : old) := (mode (phase j)).getD false
      let dirF (j : fresh) := ((longPlanFreshChoice plan j.val).getD (false,false,false,false)).1
      let pin (j : old) : ScopeKeys g os B ban Bool := (.inl (τ j.val),(Js.get (phase j)).select (τ j.val).val)
      let addr (j : old) := scopedStageClock seed ban (Js.get (phase j))
      let reset (j : old) := decodedNamedOldConeReset (os:=os) (B':=B) v vs live assayBan (dirO j) j.val
      let tag (z : fresh×Bool) := canonicalConePaidTag v vs (dirF z.1) z.1.val (live (dirF z.1) z.1.val) z.2
      let mark (j : fresh) := x (.inl (τ j.val),s (dirF j) (.inl (τ j.val)))
      let ports := Finset.univ.image tag
      let named := @Finset.image _ _ (Classical.decEq _)
        (fun j : fresh=>(τ j.val,s (dirF j) (.inl (τ j.val)))) Finset.univ
      Disjoint old fresh ∧ L≤old.card+fresh.card+114 ∧ Function.Injective tag ∧
      (∃ caller : old→Call Root g os B,
        (∀ j,pin j∈R ∧ (physicalCall (caller j)).focus⊆seed ∧
          trimPhysicalReset assayBan B (caller j)=reset j ∧ (caller j).history.back.length<q ∧
          capturedAssayCheck catalog nextCall q (caller j) (addr j) (pin j) oldTrace (R.map (fun z=>(z,x z)))) ∧
        (∀ j k : old,j≠k→Disjoint (physicalCall (caller j)).focus (physicalCall (caller k)).focus)) ∧
      (∀ j u,u∈Icc (0:ℝ) 1→callMass (reset j) q u≤(4:ℝ≥0∞)*weightENN κ u) ∧
      (∀ j k : old,phase j=phase k→ routedNamedRank (dirO j) j.val < routedNamedRank (dirO j) k.val →
        x (pin k)<x (pin j)) ∧
      (∀ j b,privateRowPass (retainedSideCatalog {ter (tag (j,b))} (rootCall (L:=B) (tag (j,b)) {tag (j,b)}))
        q (mark j)
        (fun r=>x (taggedAttachmentScopeEmbedding ban (r,s (dirF j) (.inr (r.1.root,unitAddressOfTagged r)))))) ∧
      (∀ j k : fresh,dirF j=dirF k→mark j < mark k → routedNamedRank (dirF j) k.val < routedNamedRank (dirF j) j.val) ∧
      (∀ u∈R,u∈outsideSelectedNamedAndPrivateCones (B:=B) ban (singletonEntranceScope ban ports) named) := by
  classical
  intro P G oldTrace R live s
  have hT (j : Fin Js.length) :
      (physicalCall Js[j.val].root).focus⊆seed ∧ Js[j.val].root.history.back=[] :=
    ⟨(hRoot _ (List.getElem_mem j.isLt)).1,(hRoot _ (List.getElem_mem j.isLt)).2.1⟩
  obtain ⟨O,untouched,phase,caller,hDis,hMissing,hRows,hDist,hOldPrice,hOldOrder,hNoPin,hNoPort⟩ :=
    actual_named_old_bank_is_clock_indexed_physical_parent hinit v vs hv hL τ hτ seed seen ban q hQ Js mode
      hCanon hAll hCore hCore' hBan hT hMode x hRaw assayBan hGone κ hPrice
  have hMissing' : (Finset.univ\(O∪untouched)).card≤112 := by rw [hJs] at hMissing; exact hMissing
  obtain ⟨F,dir,hFresh,hApart,hBudget,hInj,hNonPivot,hFreshRows,hFreshOrder⟩ :=
    actual_long_fresh_named_bank_restricts_the_paid_seam hinit ban v vs hv τ hτ
      (fun T hT=>⟨fun h=>hCore T hT ((hBan T hT).mp h),
        fun h=> (hBan T hT).mpr (by obtain ⟨j,rfl⟩ := h; exact hCore' j)⟩)
      x (num.symm i) legs hLeg q hDepth hQ ter hTer O untouched hDis hMissing'
  let p₀ (j : O) := Fin.cast hJs (phase j)
  let c₀ (j : F) := (dir j,false,false,false)
  let code := encodeLongNamedPlan O F p₀ c₀
  obtain ⟨hO,hF',hPO,hPF⟩ := long_plan_decodes_old_and_fresh_without_extra_permutation O F hApart p₀ c₀
  have hSel : (fun b=>(legs b).sx)=s :=
    fixed_exterior_fresh_selector_recovers_two_actual_legs num i sf sp _ hF hP
  have hRead := actual_long_fresh_named_and_private_reserve_avoids_old_reads hinit v vs τ ban seed seen q Js
    (fun J hJ=>(hRoot J hJ).1) (fun J hJ=>(hRoot J hJ).2.1)
    (fun J hJ=>by simpa [(hRoot J hJ).2.1] using hQ)
    hAll hBan x F dir (fun j=>live (dir j) j.val) (fun j=>s (dir j) (.inl (τ j.val))) ∅
    (by simp) (fun j hj=>hNoPin j (hFresh hj)) (fun j hj=>hNoPort j (hFresh hj)) (by simp)
  -- Rewrite both decoded sets at once. Phase and leg decoders
  -- reduce on their respective constituent memberships.
  refine ⟨code,?_⟩
  dsimp only
  rw [hO,hF']
  have hphase (j : O) : Fin.cast hJs.symm ((longPlanOldPhase code j.val).getD 0)=phase j := by
    rw [hPO j]
    rfl
  have hdir (j : F) : ((longPlanFreshChoice code j.val).getD (false,false,false,false)).1=dir j := by
    rw [hPF j]
    rfl
  simp only [hphase,hdir]
  have hUnit (b : Bool) : (legs b).sx=s b := congrFun hSel b
  refine ⟨hApart,hBudget,hInj,⟨caller,hRows,hDist⟩,hOldPrice,hOldOrder,?_,?_,?_⟩
  · simpa only [hUnit] using hFreshRows
  · simpa only [hUnit] using hFreshOrder
  · simpa only [Set.union_empty] using hRead

end
end JSP960.TrueFourCycle

