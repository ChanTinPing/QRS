module

public import TrueFourCycleNativeLateFixedOldRows
public import TrueFourCycleNativeLateCheckedScopeAdmission
public import TrueFourCycleNativeLateFixedOldPinProjection
public import TrueFourCycleNativeLatePhysicalRowsCalibration
@[expose] public section

/-! An actual enlarged clean stopped history certifies the
deterministic old assay programme for a phase plan. No new clock
is inspected by this certification. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open JSP960.BookJointSurvival.FirstRead JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open AnnotatedProgram MeasureTheory Set
open scoped List ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}
local instance (ban : Finset Offer) : DecidableEq (ScopeKeys g os B ban Bool) := Classical.decEq _

set_option maxHeartbeats 9500000 in
theorem actual_stopped_decoded_old_program_passes
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (q : ℕ) (hCap : q+q≤B) (hB : 0<B)
    (Js : List (ScopedStage Root g os B Bool)) (hJs : 0<Js.length)
    (hRoot : ∀ J∈Js,(physicalCall J.root).focus⊆seed ∧ J.root.history.back=[] ∧ J.root.parent=none)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (x : ScopeKeys g os B ban Bool→ℝ)
    (hRaw : ∀ j : Fin Js.length,¬RawReach (x∘scopedStageClock seed ban Js[j.val]) catalog nextCall q
      Js[j.val].root Js[j.val].horizon)
    (rows : Finset (ℕ×Edge)) (M : Finset Edge) (fallback : HostEdge g) (assayBan : Finset Offer)
    (otherSeen : Finset ℕ) (core : Finset Edge)
    (read : Finset (ScopeKeys g os B ban Bool)) (κ : ℝ)
    (hPrice : ∀ e f : HostEdge g,e≠f→∀ p : Offer,p∉(trimOffers os assayBan).toFinset→
      e.val∈faceEdges p→f.val∈faceEdges p→∀ s∈Icc (0:ℝ) 1,
      callMass (rootCall (os:=trimOffers os assayBan) (L:=B) () {e,f}) q s≤
        (4:ℝ≥0∞)*weightENN κ s) :
    let roots := range (fun j : Fin Js.length=>Js[j.val].root)
    let P := actualPresentation Root g os B hinit
    let guard := sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)
    let U := (scopedCatalogueAnswerHistory catalog seed ban q Js).stopAtMarkerGuard guard []
    let old := (U.run x).1
    let R := (U.queryProgram.run x).1
    let hs : seed⊆within seen g.toFinset := hAll.symm ▸ Finset.Subset.rfl
    let hw (T : Offer) (ht : T∈os) : faceEdges T⊆g.toFinset :=
      fun e he=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T ht)) e (mem_faceEdges.mp he))
    ∀ H : Chronology P seen old,
    let L := H.birthLog P hw hCanon hs
    let w := fun a=>(decodedOldRosterWord (os:=os) seed ban rows M a).reverse
    let tag (z : M) := decodedOldRosterAttachment (os:=os) seed ban rows M fallback z.val
    let S := retainedInteriorRoster M w tag
    let owner := staticInteriorOwner M w tag
    let pos := staticInteriorPosition M w tag
    let Ans := CatalogTape Root g os B×(Unit⊕Action (Call Root g os B) (Address Root g os B))
    let G := ((scopedTimedHistory seed ban q Js).stopAtMarkerGuard guard []).readProgram
    extraSnapshot P seed seen old=∅ →
    retainedPhysicalBirthRows L M=rows → M⊆L.ordinary →
    (∀ T∈os,T∈assayBan↔faceEdges T⊆preplantRetainedPairs L (L.retainedBirths M)) →
    core=preplantRetainedPairs L (L.retainedBirths M) →
    Chronology P otherSeen old → extraSnapshot P core otherSeen old=∅ →
    (∀ a∈R,a∈read) →
    ∃ phase : M→Fin Js.length,
      let pin := decodedPaidOldScope seed ban rows M fallback Js phase
      let pick := fun j : S=>Js[(phase (owner j)).val].select
      let addr := fun j : S=>scopedStageClock seed ban Js[(phase (owner j)).val]
      let d := decodedPaidOldReset (os:=os) seed ban assayBan rows M fallback B
      let check := oldAssayExistCheck catalog nextCall (fun _ : S=>q) addr pin
        (fun (z : Ans)=>decodedOldCallerLegal hinit otherSeen core roots assayBan d (fun _=>q-1) z.1)
        (fun (z : Ans) _=>z.1)
      (L.retainedBirths M).card≤S.card+2*M.card+M.card^2 ∧
      (∀ j,pin j∈R ∧ pin j∈read ∧ j.val.val∈assayBan) ∧
      (∀ j a,scopedReplayClockPhysical ban (addr j a)=(a.2,pick j a.2.val)) ∧
      (∀ j,∀ t∈Icc (0:ℝ) 1,callMass (d j) q t≤(4:ℝ≥0∞)*weightENN κ t) ∧
      (∀ T V : S,owner T=owner V→pos T<pos V→x (pin V)<x (pin T)) ∧
      x∈stoppedScopeCell (recordCheckedProgram check [] G) read
        (fun z=>((∀ j,pin j∈z.1) ∧ z.2.2=true)) := by
  classical
  intro roots P guard U old R hs hw H L w tag S owner pos Ans G
    hClean hRows hM hAssay hCore hOther hExtra hRead
  have hQ : q≤B := by omega
  obtain ⟨phase,caller,hBudget,hDis,hEach,hOrder⟩ :=
    literal_old_paid_bank_chronology_and_actual_rows (B':=B) hinit seed seen ban q hQ hB Js hJs hRoot
      hCanon hAll hBan x hRaw rows M fallback assayBan H hClean hRows hM hAssay
  let pin := decodedPaidOldScope seed ban rows M fallback Js phase
  let pick := fun j : S=>Js[(phase (owner j)).val].select
  let addr := fun j : S=>scopedStageClock seed ban Js[(phase (owner j)).val]
  let d := decodedPaidOldReset (os:=os) seed ban assayBan rows M fallback B
  let check := oldAssayExistCheck catalog nextCall (fun _ : S=>q) addr pin
    (fun (z : Ans)=>decodedOldCallerLegal hinit otherSeen core roots assayBan d (fun _=>q-1) z.1)
    (fun (z : Ans) _=>z.1)
  have hTrace : old<+:mixedTrace P q (Js.map (fromScopedStage seed ban x)) :=
    true_answer_sweep_stop_is_prefix_of_physical_jobs hinit seed ban q Js guard x
  have hCausal : Causal P.next (roots,∅) old := by
    obtain ⟨tail,hTail⟩ := hTrace
    apply (hTail.symm ▸ mixedTrace_causal P q _ (roots,∅) ?_).prefix
    intro T hT
    obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp hT
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hJ
    exact ⟨⟨j,hj⟩,congrArg PhysicalTimedStage.root he⟩
  have hPass : check (R.map (fun p=>(p,x p)))
      (old,Sum.map (fun _=>()) id (U.run x).2)=true := by
    unfold check
    simp only [oldAssayExistCheck,decide_eq_true_eq]
    refine ⟨caller,⟨hOther,hCausal,hExtra,hDis,?_⟩,?_⟩
    · intro j
      obtain ⟨_,_,hReset,hIn,hDepth,_,_,_,_⟩ := hEach j
      rw [hCore]
      exact ⟨hReset,by change q-1+1+(caller j).history.back.length≤B+1; omega,hIn⟩
    · simp only [pairedOldChecks,decide_eq_true_eq]
      intro j
      exact (hEach j).2.2.2.2.2.2.2.2
  refine ⟨phase,hBudget,?_,?_,?_,hOrder,?_⟩
  · intro j
    exact ⟨(hEach j).1,hRead _ (hEach j).1,(hEach j).2.1⟩
  · intro j o
    exact predictableScopedReplayClock_physical seed ban o (pick j o.2.val)
  · intro j s hs
    obtain ⟨e,f,p,hef,hEF,_,hGone,he,hf⟩ := (hEach j).2.2.2.2.2.2.2.1
    have hEq : d j=rootCall () {e,f} := by
      change (d j).focus={e,f} at hEF
      unfold d decodedPaidOldReset
      exact congrArg (rootCall ()) hEF
    change callMass (d j) q s≤_
    rw [hEq]
    exact hPrice e f hef p hGone he hf s hs
  · exact stopped_answer_history_admits_checked_read_reservation seed ban q Js guard read x check
      (fun z=>∀ j,pin j∈z.1) hRead (fun j=>(hEach j).1) hPass

end
end JSP960.TrueFourCycle
