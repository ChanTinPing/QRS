module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleNativeLateFixedOldPaidBank
public import TrueFourCycleNativeLateKnownScopeClocks
public import TrueFourCycleNativeOldPaidGeometry
@[expose] public section

/-! With the physical phase indices fixed per endpoint, the
charged decoded old slots on each owner word occur in their
literal decreasing clock order. Unvisited keys are not
identified by physical type to obtain this order. -/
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

set_option maxHeartbeats 10000000 in
theorem literal_old_paid_bank_chronology_and_actual_rows_physical_parent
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
    let pos := staticInteriorPosition M w tag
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
        (caller T).history.back.length<D ∧ (caller T).focus.card=2 ∧
        Disjoint (physicalCall (caller T)).focus seed ∧
        (let c := decodedPaidOldReset seed ban assayBan rows M fallback B' T
         ∃ e f : HostEdge g,∃ parent : Offer,e≠f ∧ c.focus={e,f}∧c.parent=none ∧
           parent ∈ os ∧ parent∉(trimOffers os assayBan).toFinset ∧ e.val∈faceEdges parent ∧ f.val∈faceEdges parent) ∧
        capturedAssayCheck catalog nextCall D (caller T) key pin old (R.map (fun v=>(v,x v)))) ∧
      ∀ T U : S,owner T=owner U → pos T<pos U →
        x (decodedPaidOldScope seed ban rows M fallback Js phase U)<
          x (decodedPaidOldScope seed ban rows M fallback Js phase T) := by
  classical
  intro P G old R hs hw H L w tag S owner pos hClean hRows hM hAssay
  let J := Js.map (fromScopedStage seed ban x)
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
  let phase' := toStage∘phase
  have hEvidence (T : S) :
      (let s := Js[(phase' (owner T)).val]
       let key := scopedStageClock seed ban s
       let pin := decodedPaidOldScope seed ban rows M fallback Js phase' T
       pin∈R ∧ T.val.val∈assayBan ∧
       trimPhysicalReset assayBan B' (c T)=decodedPaidOldReset seed ban assayBan rows M fallback B' T ∧
       (physicalCall (c T)).focus⊆preplantRetainedPairs L (L.retainedBirths M) ∧
       (c T).history.back.length<D ∧ (c T).focus.card=2 ∧
       Disjoint (physicalCall (c T)).focus seed ∧
       (let c := decodedPaidOldReset seed ban assayBan rows M fallback B' T
        ∃ e f : HostEdge g,∃ parent : Offer,e≠f ∧ c.focus={e,f}∧c.parent=none ∧
          parent ∈ os ∧ parent∉(trimOffers os assayBan).toFinset ∧ e.val∈faceEdges parent ∧ f.val∈faceEdges parent) ∧
       capturedAssayCheck catalog nextCall D (c T) key pin old (R.map (fun v=>(v,x v)))) ∧
      J[(phase (owner T)).val].get (o T)=x (decodedPaidOldScope seed ban rows M fallback Js phase' T) := by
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
    have hRowDepth := (hBound old List.prefix_rfl (c T) (o T) (hSub _ hI)).2
    have hNon : ordinaryPrivateTail ban (c T).history.back≠[] := by
      intro h
      have hS := hStem
      rw [hC] at hS
      simp only [privateCallWord,h,List.reverse_nil] at hS
      have hL := congrArg List.length hS
      change 0=(W.take i).length at hL
      have hiW : i+1<W.length := hi
      have hiL : i≤W.length := by omega
      rw [List.length_take,min_eq_left hiL] at hL
      change 0 < i at hPos
      omega
    obtain ⟨z,hPair⟩ := hFixedCall.2 hNon
    change (physicalCall (c T)).focus={L.bornEdge z false,L.bornEdge z true} at hPair
    have hNe : L.bornEdge z false≠L.bornEdge z true := by
      intro hh
      have hp : (z,false)=(z,true) := L.birth_code_injective hh
      exact Bool.noConfusion (congrArg Prod.snd hp)
    have hRowPair : (c T).focus.card=2 := by
      have hPc := congrArg Finset.card hPair
      change (physicalFocus (c T).focus).card=_ at hPc
      simpa only [physicalFocus,Finset.card_map,Finset.card_pair hNe] using hPc
    have hSeedDis : Disjoint (physicalCall (c T)).focus seed := by
      rw [hPair,Finset.disjoint_left]
      intro f hf hs
      rcases Finset.mem_insert.mp hf with rfl|hf
      · exact L.bornEdge_not_seed z false hs
      · obtain rfl := Finset.mem_singleton.mp hf
        exact L.bornEdge_not_seed z true hs
    have hSupOld : supportedFocus (c T) := by
      have hEach := (hCa.good_callers (G:=fun c=>supportedFocus c∨c.history.back=[])
        ⟨fun r hr=>by
          obtain ⟨j,rfl⟩ := hr
          exact Or.inr (hRoot' _ (List.getElem_mem j.isLt)).2.1,by simp⟩
        (fun _ u _ _=>Or.inl (eager_child_supported u.1 u.2))).2 (c T) (o T) (hSub _ hI)
      exact hEach.resolve_right (fun hh=>hNon (by simp [ordinaryPrivateTail,hh]))
    have hSuffix : ordinaryPrivateTail ban (c T).history.back<:+w u.val := by
      have hS := hStem
      rw [hC] at hS
      have hTail : ordinaryPrivateTail ban (c T).history.back=(W.take i).reverse := by
        simpa only [privateCallWord,List.reverse_reverse] using congrArg List.reverse hS
      obtain ⟨rest,hr⟩ := List.take_prefix i W
      rw [hTail]
      refine ⟨rest.reverse,?_⟩
      rw [←List.reverse_append,hr]
      simp only [W,List.reverse_reverse]
    obtain ⟨ed,fd,parent,hEF,hFoc,hParent',heP,hfP,hParentCore⟩ :=
      old_registered_retained_row_parent (g:=g) L M ban hEx (c T) hSupOld
        (hHP _ _ (hSub _ hI)) (w u.val) (hW _ u.property)
        (L.ordinary_mark_retained M u.property (hM u.property))
        hSuffix hNon hFixedCall.1 ⟨z,hPair⟩
    have hParentBan := (hAssay parent.val (List.mem_toFinset.mp parent.property)).mpr hParentCore
    have hParityPair :
        let c := decodedPaidOldReset seed ban assayBan rows M fallback B' T
        ∃ e f : HostEdge g,∃ parent : Offer,e≠f ∧ c.focus={e,f}∧c.parent=none ∧
          parent ∈ os ∧ parent∉(trimOffers os assayBan).toFinset ∧ e.val∈faceEdges parent ∧ f.val∈faceEdges parent := by
      intro reset
      change trimPhysicalReset assayBan B' (c T)=reset at hReset'
      rw [←hReset']
      refine ⟨ed,fd,parent.val,hEF,hFoc,?_,List.mem_toFinset.mp parent.property,?_,heP,hfP⟩
      · simp [trimPhysicalReset,trimPhysicalParent,hParent',hParentBan]
      · intro hh
        exact ((mem_trim_iff os assayBan parent.val).mp (List.mem_toFinset.mp hh)).2 hParentBan
    refine ⟨⟨hPass.1,hType ▸ hGone,hReset',hFocus,hRowDepth,hRowPair,hSeedDis,hParityPair,hPass.2⟩,?_⟩
    change J[j.val].get (o T)=x pin
    rw [hAt]
    change x (key (o T))=x pin
    rw [hClock]
  refine ⟨phase',c,hBudget,hDis,fun T=>(hEvidence T).1,?_⟩
  intro T U hOwner hPos
  rw [←(hEvidence U).2,←(hEvidence T).2]
  let j := phase (owner U)
  let part := cutMixedJobBlocks P D J old.length j
  let job := J[j.val]
  have hSame : part=(timed job.get catalog nextCall D job.root job.cutoff).1.take part.length := by
    obtain ⟨tail,hTail⟩ := hBlock.2.1 j
    change part++tail=(timed job.get catalog nextCall D job.root job.cutoff).1 at hTail
    rw [←hTail,List.take_left]
  have hCap : D+job.root.history.back.length≤B := by
    change D+J[j.val].root.history.back.length≤B
    simpa only [(hRoot' _ (List.getElem_mem j.isLt)).2.1,List.length_nil,Nat.add_zero] using hD
  have hI : Action.invoke (c U) (o U)∈part := (hPay U).1
  have hIT : Action.invoke (c T) (o T)∈part := by
    have hT := (hPay T).1
    change Action.invoke (c T) (o T)∈cutMixedJobBlocks P D J old.length (phase (owner T)) at hT
    rwa [hOwner] at hT
  obtain ⟨anc,hAnc,_,hPaidAnc⟩ :=
    actual_invoked_prefix_ancestors_have_their_original_clocks job.get D job.root job.cutoff hCap
      part.length (c U) (o U) (hSame ▸ hI)
  have hTWord : T.val∈privateCallWord ban (o U).1 := by
    rw [(hSel U).2.2.2.2]
    change T.val∈(w (owner U).val).reverse.take (pos U)
    have hPosT : ((w (owner U).val).reverse.take (pos U))[pos T]?=some T.val := by
      rw [List.getElem?_take_of_lt hPos,←hOwner]
      exact (hSel T).2.2.1
    exact List.mem_of_getElem? hPosT
  have hOldType : thinType ban T.val∈(c U).history.back := by
    rw [←(hGate U).2]
    exact (ordinary_private_tail_raw_sublist ban (o U).1.history.back).subset
      (List.mem_map.mpr ⟨T.val,List.mem_reverse.mp hTWord,rfl⟩)
  rw [←hAnc,(hRoot' _ (List.getElem_mem j.isLt)).2.1,List.append_nil] at hOldType
  obtain ⟨a,ha,hEq⟩ := List.mem_map.mp hOldType
  have hSameType : a.2=(o T).2 := hEq.trans (Subtype.ext (hGate T).1.symm)
  obtain ⟨hOrder,b,hb⟩ := hPaidAnc a ha
  have hb' : Action.invoke b a∈part := by rw [hSame]; exact hb
  have hc := hBlock.2.2.2 j
  have hbRead := invoke_member_keeps_caller_read hc hb'
  have htRead := invoke_member_keeps_caller_read hc hIT
  let select (j : Fin J.length) := Js[(toStage j).val].select
  have hGet (j : Fin J.length) (o : Address Root g os B) :
      J[j.val].get o=x (predictableScopedReplayClock seed ban o (select j o.2.val)) := by
    rw [hAt]
    rfl
  have hAgree := actual_old_logical_scopes_agree_on_same_type_in_each_retained_phase hinit seed seen ban D hD hB
    J x select hGet (fun _ hA=>(hRoot' _ hA).1) (fun _ hA=>(hRoot' _ hA).2)
    hCanon hAll hBan old hOld hClean j b (c T) a (o T) hbRead htRead hSameType
  change job.get (o U)<(J.get (phase (owner T))).get (o T)
  rw [hOwner]
  exact hAgree ▸ hOrder

end
end JSP960.TrueFourCycle
