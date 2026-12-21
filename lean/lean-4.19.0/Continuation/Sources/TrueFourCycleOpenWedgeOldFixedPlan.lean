module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeOldRows
public import TrueFourCycleNativeLateLongActualAssayAdmission
public import TrueFourCycleNativeLateFixedOldRows
public import TrueFourCycleNativeLateLongFullPlan
@[expose] public section

/-! The old half of an admitted long mixed chart: append the
literal ordinary rows to the certified named bank, then encode
the ordinary phases in a fixed padded plan of twenty cells. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity AnnotatedProgram MeasureTheory Set
open scoped List ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root J : Type*} {g : Graph} {os : List Offer} {B : ℕ}
local instance (ban : Finset Offer) : DecidableEq (ScopeKeys g os B ban Bool) := Classical.decEq _

set_option maxHeartbeats 10000000 in
theorem actual_long_chart_has_one_admitted_old_program_physical_parent
    [Fintype J]
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer) (q : ℕ)
    (hCap : q+q≤B) (hq : 0<q) (Js : List (ScopedStage Root g os B Bool)) (hLen : Js.length=6)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (hRoot : ∀ X∈Js,(physicalCall X.root).focus⊆seed ∧ X.root.history.back=[] ∧ X.root.parent=none)
    (x : ScopeKeys g os B ban Bool→ℝ)
    (hRaw : ∀ j : Fin Js.length,¬RawReach (x∘scopedStageClock seed ban Js[j.val]) catalog nextCall q
      Js[j.val].root Js[j.val].horizon)
    (M : Finset Edge) (hM : M.card≤20) (rows : Finset (ℕ×Edge)) (fallback : HostEdge g)
    (assayBan : Finset Offer) (core : Finset Edge) (enlarged : Finset ℕ)
    (hSub : seed⊆core) (hOldBan : ∀ T∈os,T∈assayBan↔faceEdges T⊆core)
    (read : Finset (ScopeKeys g os B ban Bool))
    (pn : J→ScopeKeys g os B ban Bool) (an : J→Address Root g os B→ScopeKeys g os B ban Bool)
    (cn : J→Call Root g os B) (dn : J→Call Unit g (trimOffers os assayBan) B)
    (hNN : ∀ j l,j≠l→Disjoint (physicalCall (cn j)).focus (physicalCall (cn l)).focus)
    (κ : ℝ) (hNP : ∀ j u,u∈Icc (0:ℝ) 1→callMass (dn j) q u≤(4:ℝ≥0∞)*weightENN κ u)
    (hPrice : ∀ e f : HostEdge g,e≠f→∀ p : Offer,p∈os→p∉(trimOffers os assayBan).toFinset→
      e.val∈faceEdges p→f.val∈faceEdges p→∀ s∈Icc (0:ℝ) 1,
      callMass (rootCall (os:=trimOffers os assayBan) (L:=B) () {e,f}) q s≤
        (4:ℝ≥0∞)*weightENN κ s) :
    let P := actualPresentation Root g os B hinit
    let guard := sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)
    let V := (scopedCatalogueAnswerHistory catalog seed ban q Js).stopAtMarkerGuard guard []
    let trace := (V.run x).1
    let R := (V.queryProgram.run x).1
    let roots := range (fun j : Fin Js.length=>Js[j.val].root)
    let hs : seed⊆within seen g.toFinset := hAll.symm ▸ Finset.Subset.rfl
    let hw (T : Offer) (ht : T∈os) : faceEdges T⊆g.toFinset :=
      fun e he=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T ht)) e (mem_faceEdges.mp he))
    let w := fun a=>(decodedOldRosterWord (os:=os) seed ban rows M a).reverse
    let tag (z : M) := decodedOldRosterAttachment (os:=os) seed ban rows M fallback z.val
    let S := retainedInteriorRoster M w tag
    let owner := staticInteriorOwner M w tag
    let pos := staticInteriorPosition M w tag
    let Ans := CatalogTape Root g os B×(Unit⊕Action (Call Root g os B) (Address Root g os B))
    let G := ((scopedTimedHistory seed ban q Js).stopAtMarkerGuard guard []).readProgram
    ∀ H : Chronology P seen trace,
    let L := H.birthLog P hw hCanon hs
    extraSnapshot P seed seen trace=∅ → retainedPhysicalBirthRows L M=rows → M⊆L.ordinary →
    core=preplantRetainedPairs L (L.retainedBirths M) →
    Chronology P enlarged trace → extraSnapshot P core enlarged trace=∅ →
    (∀ a∈R,a∈read) →
    (∀ j,pn j∈R ∧ (physicalCall (cn j)).focus⊆seed ∧ trimPhysicalReset assayBan B (cn j)=dn j ∧
      (cn j).history.back.length<q ∧
      capturedAssayCheck catalog nextCall q (cn j) (an j) (pn j) trace (R.map (fun v=>(v,x v)))) →
    ∃ phaseCode : Fin 20→Fin 6,
      let phase (j : M) := Fin.cast hLen.symm (decodeExteriorOldPhase M hM phaseCode j)
      let pp := decodedPaidOldScope seed ban rows M fallback Js phase
      let ap := fun j : S=>scopedStageClock seed ban Js[(phase (owner j)).val]
      let dp := decodedPaidOldReset (os:=os) seed ban assayBan rows M fallback B
      let d := Sum.elim dn dp
      let pin := Sum.elim pn pp
      let k := fun _ : J⊕S=>q-1
      let check := oldAssayExistCheck catalog nextCall (fun j=>k j+1) (Sum.elim an ap) pin
        (fun (z : Ans)=>decodedOldCallerLegal hinit enlarged core roots assayBan d k z.1)
        (fun (z : Ans) _=>z.1)
      (L.retainedBirths M).card≤S.card+2*M.card+M.card^2 ∧
      (∀ j : S,j.val.val∈assayBan) ∧
      (∀ j : J⊕S,pin j∈read) ∧
      (∀ j u,u∈Icc (0:ℝ) 1→callMass (d j) q u≤(4:ℝ≥0∞)*weightENN κ u) ∧
      (∀ j k : S,owner j=owner k→pos j<pos k→ x (pp k)<x (pp j)) ∧
      x∈stoppedScopeCell (recordCheckedProgram check [] G) read
        (fun z=>((∀ j,pin j∈z.1) ∧ z.2.2=true)) := by
  classical
  intro P guard V trace R roots hs hw w tag S owner pos Ans G H L hClean hBirth hOrd hCore hChron hZero hR hN
  have hBan' (T : Offer) (hT : T∈os) : T∈assayBan↔
      faceEdges T⊆preplantRetainedPairs L (L.retainedBirths M) := by rw [hOldBan T hT,←hCore]
  have hQ : q≤B := by omega
  have hB : 0<B := by omega
  obtain ⟨p,cp,hBudget,hPP,hEach,hOrder⟩ :=
    literal_old_paid_bank_chronology_and_actual_rows_physical_parent (B':=B) hinit seed seen ban q hQ hB Js
      (by omega) hRoot hCanon hAll hBan x hRaw rows M fallback assayBan H hClean hBirth hOrd hBan'
  obtain ⟨code,hCode⟩ := capped_exterior_phase_decoding_surjective M hM (fun j=>Fin.cast hLen (p j))
  let phase (j : M) := Fin.cast hLen.symm (decodeExteriorOldPhase M hM code j)
  have hp : phase=p := by funext j; unfold phase; rw [hCode]; rfl
  refine ⟨code,?_⟩
  dsimp only
  rw [show (fun j=>Fin.cast hLen.symm (decodeExteriorOldPhase M hM code j))=p from hp]
  let pp := decodedPaidOldScope seed ban rows M fallback Js p
  let ap := fun j : S=>scopedStageClock seed ban Js[(p (owner j)).val]
  let dp := decodedPaidOldReset (os:=os) seed ban assayBan rows M fallback B
  have hP (j : S) : pp j∈R ∧ (physicalCall (cp j)).focus⊆core ∧
      trimPhysicalReset assayBan B (cp j)=dp j ∧ (cp j).history.back.length<q ∧
      Disjoint (physicalCall (cp j)).focus seed ∧
      capturedAssayCheck catalog nextCall q (cp j) (ap j) (pp j) trace (R.map (fun v=>(v,x v))) := by
    obtain ⟨hRead,_,hReset,hF,hDepth,_,hDis,_,hPaid⟩ := hEach j
    exact ⟨hRead,hCore.symm ▸ hF,hReset,hDepth,hDis,hPaid⟩
  obtain ⟨hPin,hCell⟩ := actual_long_joined_old_assays_admit_fixed_stopped_cell hinit seed seen ban q hCap hq
    Js core hSub enlarged assayBan x read cn cp dn dp an ap pn pp hNN hPP hChron hZero hR hN hP
  have hpAt (j : M) : Fin.cast hLen.symm (decodeExteriorOldPhase M hM code j)=p j := congrFun hp j
  simp only [hpAt]
  refine ⟨hBudget,fun j=>(hEach j).2.1,hPin,?_,hOrder,hCell⟩
  rintro (j|j) s hs
  · exact hNP j s hs
  · obtain ⟨e,f,p,hef,hEF,_,hReal,hGone,he,hf⟩ := (hEach j).2.2.2.2.2.2.2.1
    have hEq : dp j=rootCall () {e,f} := by
      change (dp j).focus={e,f} at hEF
      unfold dp decodedPaidOldReset
      exact congrArg (rootCall ()) hEF
    change callMass (dp j) q s≤_
    rw [hEq]
    exact hPrice e f hef p hReal hGone he hf s hs

end
end JSP960.TrueFourCycle

