module

public import TrueFourCycleThinEmptyTicketCarrier
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem off_thin_empty_native_reads_ticket
    (N d a b : ℕ) (G : Graph) (e : Edge) (base : Offer) (old : Bool)
    (hSort : ∀ f∈G.toFinset,f.1<f.2) (he : e∈G.toFinset) (hm : 0<a+b)
    (z : DegreeGateHostMarkedObject) (hz : z∈offThinEmptyCell N d a b G base old)
    (hRoot : z.1=e) :
    ∃ q : OffThinEmptyEnvelopes N G e he hSort a b old,OffThinEmptyTicketRepresents q z := by
  obtain ⟨hZ,hTag⟩ := (off_thin_empty_cell_mem N d a b G base old z).mp hz
  have hRet : let q := offNativeSelectedMarkedSector N d a b 0 (a+b+1) G base ⟨z,hZ⟩
      q=.returnOld ∨ q=.returnShort ∨ q=.returnLong := by
    cases old <;> simp_all
  obtain ⟨_,_,_,hCut,hAllowL,hAllowR,hOne⟩ :=
    off_thin_native_single_alias_raw_fields N d a b 0 (a+b+1) G base z hZ hRet
  obtain ⟨x,s,y,L,V,I,hE,hL,hV,hTraceL,hTraceR,hYL,hYR,hJoin,hLen,hChain,hRep,hBan⟩ :=
    off_thin_empty_native_selector_read_tape N d a b (a+b+1) G base z hZ hm hRet
  have hEdge : e=edge x s := hRoot.symm.trans hE
  have hPort : ∃ side : Bool,offThinEmptyAnchor e side=x ∧ offThinEmptyStart e side=s := by
    have hId : edge e.1 e.2=e := by
      cases e
      exact edge_of_le (hSort _ he).le
    rcases edge_eq_iff.mp (hId.trans hEdge) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact ⟨true,h₁,h₂⟩
    · exact ⟨false,h₂,h₁⟩
  obtain ⟨side,hx,hs⟩ := hPort
  let R := I++[s]
  let A := offThinEmptyPhysicalPort G e he hSort side
  have hR : R.length=a+b := by simpa [R] using hLen
  have hB : offNativePairFootprint e [] []={e.1,e.2} := by
    simp [offNativePairFootprint,offRawFaceVerts]
  have hPair : ({x,s}:Finset ℕ)={e.1,e.2} := by
    rw [hEdge]
    rcases le_total x s with h|h
    · rw [edge_of_le h]
    · rw [edge_comm x s,edge_of_le h,Finset.pair_comm]
  have hGeom : R∈offThinEmptyPortRims G e he hSort side (a+b) := by
    unfold offThinEmptyPortRims
    change R∈offThinPhysicalRimListRoster G A.x hSort (a+b) A.s A.t {e.1,e.2}
    apply (off_thin_physical_rim_list_mem_iff G A.x hSort (a+b) hm A.s A.t _ R hR).mpr
    obtain ⟨hxA,hsA,hSame⟩ := off_thin_empty_physical_port_labels G e he hSort side
    change A.x.val=offThinEmptyAnchor e side at hxA
    change offThinSpokeLabel G A.x hSort A.s=offThinEmptyStart e side at hsA
    change A.s=A.t at hSame
    have hLast : R.getLast?.getD s=s := by simp [R,List.getLast?_append]
    have hU : s::R=(s::I)++[s] := rfl
    rw [←hSame,hxA,hsA,hx,hs,hU,hLast,hR,←hPair]
    exact ⟨hChain,rfl,by simpa only [hLen] using hRep,by simpa only [hLen] using hBan⟩
  have hAt : (s::R)[a]?=some y := by
    change ((s::I)++[s])[a]?=some y
    rw [←hJoin,←hL]
    exact off_thin_joined_rim_centre s s y L V hYR
  let f := edge x y
  let T := liveProposals (physicalCompleteOffers N) G
  have hEnd : degreeGateWordEnd z.1 z.2.1.1=f := by
    simpa only [←hE,hYL,Option.getD_some,f] using off_thin_rim_word_end x s L _ hTraceL
  let W := z.2.1.1
  let W' := z.2.1.2
  have hPaint : offNativePairFootprint e W W'={e.1,e.2}∪I.toFinset := by
    have H := off_thin_joined_ban_eq e [] [] W W' x s s y L V I hTraceL hTraceR hYL hYR
      (by omega) hJoin.symm
    rw [hB,hPair] at H
    exact H (Finset.Subset.refl _) (Finset.Subset.refl _)
  have hRow : (e,(W,W'),z.2.2)∈if old then offThinActualCompleteOldTipRow T e W W' f.1 f.2
      else offShortActualCompleteFreshTipRow T e W W' f.1 f.2 := by
    have hz' : (e,(W,W'),z.2.2)=z := Prod.ext hRoot.symm rfl
    cases old
    · have H := off_thin_native_fresh_selected_mem_complete_row N d a b 0 (a+b+1) G base z hZ hTag
      change z∈offShortActualCompleteFreshTipRow T z.1 W W'
        (degreeGateWordEnd z.1 W).1 (degreeGateWordEnd z.1 W).2 at H
      rw [hEnd,hRoot] at H
      simpa only [Bool.false_eq_true,if_false,hz'] using H
    · have H := off_thin_old_selected_mem_complete_row N d a b 0 (a+b+1) G base z hZ hTag
      change z∈offThinActualCompleteOldTipRow T z.1 W W'
        (degreeGateWordEnd z.1 W).1 (degreeGateWordEnd z.1 W).2 at H
      rw [hEnd,hRoot] at H
      simpa only [if_true,hz'] using H
  have hTip : z.2.2∈offThinEmptyRimTipSet N G e side a R old := by
    unfold offThinEmptyRimTipSet
    dsimp only
    rw [hx,hs,hAt,Option.getD_some]
    change z.2.2∈(offFreshIncidentOffers T f.1 f.2).filter
      (fun τ=>decide (degreeGateThird (canonicalEdge f.1 f.2) τ∈{e.1,e.2}∪R.dropLast.toFinset)=old)
    rw [show R.dropLast=I from List.dropLast_concat]
    cases old
    · obtain ⟨τ,hτ,hObj⟩ := Finset.mem_map.mp hRow
      have hMark : τ=z.2.2 := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.2) hObj
      obtain ⟨hLive,hNew⟩ := Finset.mem_filter.mp (hMark ▸ hτ)
      exact Finset.mem_filter.mpr ⟨hLive,decide_eq_false (by simpa only [hPaint] using hNew)⟩
    · obtain ⟨τ,hτ,hObj⟩ := Finset.mem_map.mp hRow
      have hMark : τ=z.2.2 := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.2) hObj
      obtain ⟨hLive,hOld,_,_,_⟩ := Finset.mem_filter.mp (hMark ▸ hτ)
      exact Finset.mem_filter.mpr ⟨hLive,decide_eq_true (by simpa only [hPaint] using hOld)⟩
  refine ⟨⟨side,⟨R,hGeom⟩,⟨z.2.2,hTip⟩⟩,?_⟩
  dsimp only [OffThinEmptyTicketRepresents]
  refine ⟨L,V,y,W,W',hL,hV,?_,?_,?_,?_,?_,?_,?_,
      off_thin_empty_native_word_ne N d a b G z hZ,hCut,?_,?_,?_⟩
  · simpa only [hs] using hYL
  · simpa only [hs] using hYR
  · simpa only [hs,R] using hJoin.symm
  · simpa only [hx,hs] using hTraceL
  · simpa only [hx,hs] using hTraceR
  · simpa only [hRoot] using hAllowL
  · simpa only [hRoot] using hAllowR
  · simpa only [hRoot,Nat.sub_zero] using hOne
  · simpa only [hx] using hRow
  · exact Prod.ext hRoot rfl

private theorem off_thin_empty_ticket_mark_unique
    {N : ℕ} {G : Graph} {e : Edge} {he : e∈G.toFinset}
    {hSort : ∀ f∈G.toFinset,f.1<f.2} {a b : ℕ} {old : Bool}
    (q : OffThinEmptyEnvelopes N G e he hSort a b old) (z z' : DegreeGateHostMarkedObject)
    (h : OffThinEmptyTicketRepresents q z) (h' : OffThinEmptyTicketRepresents q z') : z=z' := by
  rcases q with ⟨side,R,τ⟩
  obtain ⟨L,V,y,W,W',hL,_,hYL,hYR,hJoin,hWL,hWR,_,_,_,_,_,_,rfl⟩ := h
  obtain ⟨L',V',y',U,U',hL',_,hYL',hYR',hJoin',hUL,hUR,_,_,_,_,_,_,hZ⟩ := h'
  obtain ⟨hl,hr⟩ := off_thin_joined_arm_split_unique _ _ _ _ _ _ _ _ (hL.trans hL'.symm)
    hYL hYL' hYR hYR' (hJoin.symm.trans hJoin')
  subst L'; subst V'
  have h₁ := off_thin_words_unique_from_rim _ _ _ W U hWL hUL
  have h₂ := off_thin_words_unique_from_rim _ _ _ W' U' hWR hUR
  simpa only [←h₁,←h₂] using hZ.symm

private theorem off_thin_empty_mark_ticket_unique
    {N : ℕ} {G : Graph} {e : Edge} {he : e∈G.toFinset}
    {hSort : ∀ f∈G.toFinset,f.1<f.2} {a b : ℕ} {old : Bool}
    (hm : 0<a+b) (q q' : OffThinEmptyEnvelopes N G e he hSort a b old)
    (z : DegreeGateHostMarkedObject) (h : OffThinEmptyTicketRepresents q z)
    (h' : OffThinEmptyTicketRepresents q' z) : q=q' := by
  rcases q with ⟨side,⟨R,hR⟩,⟨τ,hτ⟩⟩
  rcases q' with ⟨side',⟨R',hR'⟩,⟨τ',hτ'⟩⟩
  obtain ⟨L,V,y,W,W',hL,hV,_,_,hJoin,hTraceL,hTraceR,_,_,_,_,_,_,hZ⟩ := h
  obtain ⟨L',V',y',U,U',_,_,_,_,hJoin',hTraceL',hTraceR',_,_,_,_,_,_,hZ'⟩ := h'
  let x := offThinEmptyAnchor e side
  let s := offThinEmptyStart e side
  let x' := offThinEmptyAnchor e side'
  let s' := offThinEmptyStart e side'
  have hPorts : e=edge x s := (off_thin_empty_port_edge e (hSort e he).le side).symm
  have hPorts' : e=edge x' s' := (off_thin_empty_port_edge e (hSort e he).le side').symm
  have hMarks := hZ.symm.trans hZ'
  have hWL : W=U := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.1) hMarks
  have hWR : W'=U' := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.2) hMarks
  have hTip : τ=τ' := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.2) hMarks
  obtain ⟨_,_,hx,_,_,hA,hB⟩ := off_thin_native_rim_key_unique e [] [] [] [] W W' U U'
    x x' s s s' s' L V L' V' rfl rfl hWL hWR hPorts hPorts hPorts' hPorts'
    hTraceL hTraceR hTraceL' hTraceR' (by omega)
  have hSide : side=side' := by
    have hNe := (hSort e he).ne
    unfold x x' offThinEmptyAnchor at hx
    cases side <;> cases side' <;> simp_all [Ne.symm hNe]
  subst side'; subst L'; subst V'
  have hTape : R=R' := (List.cons.inj (hJoin.trans hJoin'.symm)).2
  subst R'; subst τ'
  rfl

/-- Literal bijection at the same accepted host and native depth.
No orientation is discarded until the signed score is formed. -/
def off_thin_empty_actual_ticket_equiv
    (N d a b : ℕ) (G : Graph) (e : Edge) (base : Offer) (old : Bool)
    (hSort : ∀ f∈G.toFinset,f.1<f.2) (he : e∈G.toFinset)
    (hN : e∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G))
    (hm : 0<a+b) (hd : a+b<d) :
    OffThinEmptyTickets N G e he hSort a b old ≃
      ↥((offThinEmptyCell N d a b G base old).filter fun z=>z.1=e) := by
  let F (q : OffThinEmptyTickets N G e he hSort a b old) :
      ↥((offThinEmptyCell N d a b G base old).filter fun z=>z.1=e) :=
    ⟨q.property.choose,Finset.mem_filter.mpr
      (off_thin_empty_physical_ticket_admit N d a b G e base old hSort he hN hd q.val
        q.property.choose q.property.choose_spec)⟩
  have hF (q : OffThinEmptyTickets N G e he hSort a b old) :
      OffThinEmptyTicketRepresents q.val (F q).val := q.property.choose_spec
  refine Equiv.ofBijective F ⟨?_,?_⟩
  · intro q q' hEq
    exact Subtype.ext (off_thin_empty_mark_ticket_unique hm q.val q'.val (F q).val
      (hF q) (by rw [hEq]; exact hF q'))
  · intro z
    obtain ⟨hz,hr⟩ := Finset.mem_filter.mp z.property
    obtain ⟨q,hq⟩ := off_thin_empty_native_reads_ticket N d a b G e base old hSort he hm z.val hz hr
    let t : OffThinEmptyTickets N G e he hSort a b old := ⟨q,z.val,hq⟩
    exact ⟨t,Subtype.ext (off_thin_empty_ticket_mark_unique q (F t).val z.val (hF t) hq)⟩

/-- Physical cardinal product before any expectation or any
absolute value. Each terminal row is its true live incident row. -/
theorem off_thin_empty_actual_card_product
    (N d a b : ℕ) (G : Graph) (e : Edge) (base : Offer) (old : Bool)
    (hSort : ∀ f∈G.toFinset,f.1<f.2) (he : e∈G.toFinset)
    (hN : e∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G))
    (hm : 0<a+b) (hd : a+b<d) :
    ((offThinEmptyCell N d a b G base old).filter (fun z=>z.1=e)).card≤
      ∑ side : Bool,∑ R : ↥(offThinEmptyPortRims G e he hSort side (a+b)),
        (offThinEmptyRimTipSet N G e side a R.val old).card := by
  let E := off_thin_empty_actual_ticket_equiv N d a b G e base old hSort he hN hm hd
  rw [←Fintype.card_coe,←Fintype.card_congr E]
  refine (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq ?_
  simp only [OffThinEmptyEnvelopes,Fintype.card_sigma,Fintype.card_coe]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
