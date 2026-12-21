module

public import TrueFourCycleNativeLateAllChartWords
public import TrueFourCycleNativeLateStaticOldOwners
public import TrueFourCycleNativeLateIndexedAssay
public import TrueFourCycleNativePrivateLogicalCatalog
@[expose] public section

/-! The decoded old bank has fixed callers and pins. The only
metadata chosen by the sweep is one of its literal phase numbers
per endpoint word. Everything at an interior row is then fixed
by the physical shape, its word, its owner, and that phase. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open JSP960.BookJointSurvival.FirstRead JSP960.BookPrivateCavity
open AnnotatedProgram Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B B' : ℕ}
local instance (ban : Finset Offer) : DecidableEq (ScopeKeys g os B ban Rep) := Classical.decEq _

def decodedPaidOldScope
    (seed : Finset Edge) (ban : Finset Offer) (rows : Finset (ℕ×Edge)) (M : Finset Edge)
    (fallback : HostEdge g) (Js : List (ScopedStage Root g os B Rep))
    (phase : M→Fin Js.length) :
    let w := fun a=>(decodedOldRosterWord (os:=os) seed ban rows M a).reverse
    let tag (q : M) := decodedOldRosterAttachment (os:=os) seed ban rows M fallback q.val
    ↑(retainedInteriorRoster M w tag) → ScopeKeys g os B ban Rep := by
  intro w tag T
  let a := staticInteriorOwner M w tag T
  let i := staticInteriorPosition M w tag T
  let word := (w a.val).reverse
  exact (.inr (tag a,(decodedInteriorLogicalCall ban (tag a) rows (word.take i),T.val)),
    Js[(phase a).val].select T.val.val)

def decodedPaidOldReset
    (seed : Finset Edge) (ban assayBan : Finset Offer) (rows : Finset (ℕ×Edge)) (M : Finset Edge)
    (fallback : HostEdge g) (B' : ℕ) :
    let w := fun a=>(decodedOldRosterWord (os:=os) seed ban rows M a).reverse
    let tag (q : M) := decodedOldRosterAttachment (os:=os) seed ban rows M fallback q.val
    ↑(retainedInteriorRoster M w tag) → Call Unit g (trimOffers os assayBan) B' := by
  intro w tag T
  let q := staticInteriorOwner M w tag T
  let i := staticInteriorPosition M w tag T
  let word := (w q.val).reverse
  exact rootCall () (match (word.take i).getLast? with
    | none=>∅
    | some p=>decodedHostWordHeadFocus rows p.val)

set_option maxHeartbeats 10000000 in
theorem literal_old_paid_rows_have_fixed_decoded_keys_and_resets
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (D : ℕ) (hD : D≤B) (hB : 0<B)
    (Js : List (ScopedStage Root g os B Rep)) (hJs : 0<Js.length)
    (hRoot : ∀ J∈Js,(physicalCall J.root).focus⊆seed ∧ J.root.history.back=[] ∧ J.root.parent=none)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (x : ScopeKeys g os B ban Rep→ℝ)
    (hRaw : ∀ j : Fin Js.length,¬RawReach (x∘scopedStageClock seed ban Js[j.val]) catalog nextCall D
      Js[j.val].root Js[j.val].horizon)
    (rows : Finset (ℕ×Edge)) (M : Finset Edge) (fallback : HostEdge g) (assayBan : Finset Offer) :
    let P := actualPresentation Root g os B hinit
    let G := (scopedCatalogueAnswerHistory catalog seed ban D Js).stopAtMarkerGuard
      (sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)) []
    let old := (G.run x).1
    let R := (G.queryProgram.run x).1
    let hs : seed⊆within seen g.toFinset := hAll.symm ▸ Finset.Subset.rfl
    let hw (T : Offer) (ht : T∈os) : faceEdges T⊆g.toFinset :=
      fun e he=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T ht)) e (mem_faceEdges.mp he))
    ∀ H : Chronology P seen old,
    let L := H.birthLog P hw hCanon hs
    let w := fun a=>(decodedOldRosterWord (os:=os) seed ban rows M a).reverse
    let tag (q : M) := decodedOldRosterAttachment (os:=os) seed ban rows M fallback q.val
    let S := retainedInteriorRoster M w tag
    let owner := staticInteriorOwner M w tag
    extraSnapshot P seed seen old=∅ →
    retainedPhysicalBirthRows L M=rows → M⊆L.ordinary →
    (∀ T∈os,T∈assayBan↔faceEdges T⊆preplantRetainedPairs L (L.retainedBirths M)) →
    ∃ (phase : M→Fin Js.length) (caller : S→Call Root g os B),
      (L.retainedBirths M).card≤S.card+2*M.card+M.card^2 ∧
      (∀ T U : S,T≠U→Disjoint (physicalCall (caller T)).focus (physicalCall (caller U)).focus) ∧
      (∀ T : S,
        let s := Js[(phase (owner T)).val]
        let key := scopedStageClock seed ban s
        let pin := decodedPaidOldScope seed ban rows M fallback Js phase T
        pin∈R ∧ T.val.val∈assayBan ∧
        trimPhysicalReset assayBan B' (caller T)=decodedPaidOldReset seed ban assayBan rows M fallback B' T ∧
        (physicalCall (caller T)).focus⊆preplantRetainedPairs L (L.retainedBirths M) ∧
        capturedAssayCheck catalog nextCall D (caller T) key pin old (R.map (fun v=>(v,x v)))) := by
  classical
  intro P G old R hs hw H L w tag S owner hClean hRows hM hAssay
  let J := Js.map (fromScopedStage seed ban x)
  let pos := staticInteriorPosition M w tag
  let toStage : Fin J.length→Fin Js.length := Fin.cast (List.length_map _)
  have hAt (j : Fin J.length) : J[j.val]=fromScopedStage seed ban x Js[(toStage j).val] :=
    List.getElem_map (fromScopedStage seed ban x)
  have hRoot' (A : MixedJob (Address Root g os B) (Call Root g os B) ℝ) (hA : A∈J) :
      (physicalCall A.root).focus⊆seed ∧ A.root.history.back=[] ∧ A.root.parent=none := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hA
    exact hRoot j hj
  have hStart (A : MixedJob (Address Root g os B) (Call Root g os B) ℝ) (hA : A∈J) :
      (physicalCall A.root).focus⊆seed ∧ A.root.history.back=[] :=
    ⟨(hRoot' A hA).1,(hRoot' A hA).2.1⟩
  have hSeen (A : MixedJob (Address Root g os B) (Call Root g os B) ℝ) (hA : A∈J) :
      coversFocus seen (physicalCall A.root).focus := by
    intro e he
    have hE : e∈within seen g.toFinset := hAll.symm ▸ (hRoot' A hA).1 he
    exact (Finset.mem_filter.mp hE).2
  have hRaw' (j : Fin J.length) : ¬RawReach J[j.val].get catalog nextCall D
      J[j.val].root J[j.val].cutoff := by
    rw [hAt]
    exact hRaw (toStage j)
  have hOld : old<+:mixedTrace P D J :=
    true_answer_sweep_stop_is_prefix_of_physical_jobs hinit seed ban D Js
      (sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)) x
  have hBound := actual_old_prefix_and_declared_markers_have_local_bounds hinit seed seen D J
    hSeen hStart old hOld []
  simp only [List.flatMap_nil,List.append_nil] at hBound
  have hDepth (c : Call Root g os B) (o : Address Root g os B) (ho : Action.invoke c o∈old) :
      c.history.back.length<B := ((hBound old List.prefix_rfl c o ho).2).trans_le hD
  have j₀ : Fin J.length := ⟨0,by simpa [J] using hJs⟩
  obtain ⟨hReg,hRead⟩ := all_chart_mark_words_are_original_old_reads hinit seed seen ban D hD hB J
    hSeen hRoot' old hOld H hClean hCanon hAll hBan rows M fallback hRows hM
  have hW (a : Edge) (ha : a∈M) : RegisteredPortWord L ban a (w a) := hReg a ha
  have hRead' (a : M) (ha : (w a.val).reverse≠[]) :
      OldPrivateReadWord seed ban (tag a) old (w a.val).reverse := by
    simpa only [w,List.reverse_reverse] using hRead a.val a.property
      (by simpa only [w,List.reverse_reverse] using ha)
  obtain ⟨phase,c,o,hBudget,hDis,hGate,hSel,hPay⟩ :=
    actual_old_gates_in_static_word_owner_roster hinit seed seen ban D hD J j₀ hSeen hStart hRaw'
      old hOld H hClean hCanon hAll hBan M w tag hRead' hW
  let roots := range (fun j : Fin J.length=>J[j.val].root)
  have hCa : Causal nextCall (roots,∅) old := by
    obtain ⟨tail,hTail⟩ := hOld
    apply (hTail.symm ▸ mixedTrace_causal P D J (roots,∅) ?_).prefix
    intro A hA
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hA
    exact ⟨⟨i,hi⟩,congrArg MixedJob.root he⟩
  have hR : ∀ r∈roots,(physicalCall r).focus⊆seed := by
    rintro _ ⟨i,rfl⟩
    exact (hRoot' _ (List.getElem_mem i.isLt)).1
  have hParent : ∀ r∈roots,r.history.back.head?=r.parent := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨_,hEmpty,hNo⟩ := hRoot' _ (List.getElem_mem i.isLt)
    rw [hEmpty,hNo,List.head?_nil]
  have hHP := (actual_catalog_caller_history_head hinit hCa hB hParent).2
  have hBlock := actual_mixed_prefix_cut_blocks P D J hOld seen
    (fun j=>hSeen _ (List.getElem_mem j.isLt))
  refine ⟨toStage∘phase,c,hBudget,hDis,?_⟩
  intro T
  let u := owner T
  let i := pos T
  let j := phase u
  let W := (w u.val).reverse
  let job := J[j.val]
  let s := Js[(toStage j).val]
  let part := cutMixedJobBlocks P D J old.length j
  let key := scopedStageClock seed ban s
  let pin := decodedPaidOldScope seed ban rows M fallback Js (toStage∘phase) T
  have hSub (z) (hz : z∈part) : z∈old := (hBlock.1 _).mpr ⟨j,hz⟩
  have hI : Action.invoke (c T) (o T)∈part := (hPay T).1
  have hReadT := invoke_member_keeps_caller_read (hBlock.2.2.2 j) hI
  have hFixedCall := actual_clean_caller_has_canonical_word hinit H hCa hSub hCanon hAll hR
    ban hBan hClean job.root (hStart _ (List.getElem_mem j.isLt)).1
    (hStart _ (List.getElem_mem j.isLt)).2 (hBlock.2.2.2 j)
    (fun a b hh=>hDepth a b (hSub _ hh)) (c T) (o T) hReadT
  obtain ⟨hi,hPos,hLetter,hTag,hStem⟩ := hSel T
  have hC : (o T).1=c T := (hGate T).2
  have hType : (o T).2.val=T.val.val := (hGate T).1
  have hOff : (o T).2.val∉ban := by
    rw [hType]
    exact ((mem_trim_iff os ban T.val.val).mp (List.mem_toFinset.mp T.val.property)).2
  have hLetter' : W[i]?=some (trimmedPresentType ban (o T).2 hOff) := by
    rw [hLetter]
    exact congrArg some (Subtype.ext hType.symm)
  have hEx : L.extra=∅ := (H.extraSnapshot_eq P hw hCanon hs).symm.trans hClean
  have hPin := old_interior_logical_caller_is_exact_decoded_call (B':=B') L M ban assayBan hEx hAssay u.val
    (w u.val) (hW u.val u.property) (L.ordinary_mark_retained M u.property (hM u.property))
    i hi hPos (c T) (o T) hC (hHP _ _ (hSub _ hI)) hOff (tag u) hTag
    hLetter' (by simpa only [hC] using hStem) hFixedCall.1 hFixedCall.2 (s.select (o T).2.val)
  obtain ⟨hGone,p,hP,hReset,hKey⟩ := hPin
  rw [hRows] at hReset hKey
  change predictableScopedReplayClock seed ban (o T) (s.select (o T).2.val)=_ at hKey
  have hClock : key (o T)=pin := by
    change predictableScopedReplayClock seed ban (o T) (s.select (o T).2.val)=_
    rw [hKey]
    have hTV : trimmedPresentType ban (o T).2 hOff=T.val := Subtype.ext hType
    simp only [hType,hTV]
    rfl
  have hReset' : trimPhysicalReset assayBan B' (c T)=decodedPaidOldReset seed ban assayBan rows M fallback B' T := by
    rw [hReset]
    simp only [decodedPaidOldReset]
    dsimp only [W,u,i,owner,pos] at hP
    rw [hP]
  have hPass := indexed_actual_cut_row_has_read_only_positive_assay hinit seed ban D x Js
    (sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)) (toStage j) (c T) (o T)
    (hRaw (toStage j)) hI
  change key (o T)∈R ∧ capturedAssayCheck catalog nextCall D (c T) key (key (o T)) old
    (R.map (fun v=>(v,x v))) at hPass
  rw [hClock] at hPass
  have hFocus (e : Edge) (he : e∈(physicalCall (c T)).focus) :
      e∈preplantRetainedPairs L (L.retainedBirths M) := by
    have hh := congrArg Call.focus hReset
    change (c T).focus=decodedHostWordHeadFocus rows p.val at hh
    obtain ⟨v,hv,hEq⟩ := Finset.mem_map.mp he
    change v.val=e at hEq
    rw [hh] at hv
    have hC := (Finset.mem_filter.mp hv).2
    obtain ⟨f,hf,he'⟩ := Finset.mem_biUnion.mp hC
    have hf' := (Finset.mem_filter.mp hf).1
    rw [←hRows] at hf'
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hf'
    rw [decoded_old_birth_row_spokes_matches] at he'
    have hS : ∃ b,L.bornEdge j b=v.val := by
      rcases Finset.mem_insert.mp he' with h|h
      · exact ⟨false,h.symm⟩
      · exact ⟨true,(Finset.mem_singleton.mp h).symm⟩
    obtain ⟨b,hb⟩ := hS
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(j,b),
      Finset.mem_product.mpr ⟨hj,Finset.mem_univ _⟩,hb.trans hEq⟩)
  exact ⟨hPass.1,hType ▸ hGone,hReset',hFocus,hPass.2⟩

end
end JSP960.TrueFourCycle
